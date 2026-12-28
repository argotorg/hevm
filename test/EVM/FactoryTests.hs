module EVM.FactoryTests (tests) where

import Control.Monad (forM_)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.ST (stToIO)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (amsterdamCodeSize, defaultVMOpts, initialContract, makeVm)
import EVM.Assembler (assembleBytes)
import EVM.Block (World)
import EVM.Concrete qualified as Concrete
import EVM.Effects (runApp)
import EVM.FeeSchedule (feeSchedule)
import EVM.Fetch qualified as Fetch
import EVM.Sign qualified as Sign
import EVM.Solvers (checkSatWithProps)
import EVM.Stepper qualified as Stepper
import EVM.SymExec qualified as Sym
import EVM.Test.Helpers (hex, test, withDefaultSolver)
import EVM.Transaction qualified as Tx
import EVM.Types hiding (Expr(balance, nonce))

-- EIP-7997 specifies an ordinary account in the chain's allocation.
factory :: Addr
factory = 0x4e59b44847b379578588920ca78fbf26c0b4956c

factoryCode :: ByteString
factoryCode = hex $
  "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0" <>
  "3601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3"

factoryAccount :: Contract
factoryAccount = runtime factoryCode

runtime :: ByteString -> Contract
runtime bytes = (initialContract (RuntimeCode (ConcreteRuntimeCode bytes))) { nonce = Just 1 }

payer :: Addr
payer = fromJust (Sign.deriveAddr 1)

world :: World
world = Map.fromList [(LitAddr factory, factoryAccount), (LitAddr payer, Tx.newAccount{balance = Lit 100})]

-- tests@v21.0.3, Amsterdam test_factory_calldata_layouts[salt_zero, salt_max].
initcode, deployed :: ByteString
initcode = hex "610005600081600b8239f3" <> deployed
deployed = hex "60016000f3"

zeroSaltAddr :: Addr
zeroSaltAddr = 0x097d82e35b5b4bdc26453ed0962d05da3cb6f59a

vectors :: [(W256, Addr)]
vectors = [(0, zeroSaltAddr), (maxBound, 0x62a472356b5aa3561c704a26526978bfe6f6eb19)]

execute :: World -> Tx.Transaction -> IO (VM Concrete)
execute accounts tx = do
  let ctx = Tx.TxContext 1 feeSchedule amsterdamCodeSize 0 1 120000000 120000000 0
  checked <- either (assertFailure . show) pure (Tx.validateTransaction ctx accounts tx)
  vm <- stToIO $ makeVm $ Tx.transactionOptions checked accounts defaultVMOpts
  start <- stToIO $ Tx.initCheckedTx checked vm{env = vm.env{contracts = accounts}}
  runApp $ Stepper.interpret Fetch.noRpcConcreteFetcher start Stepper.runFully

call :: World -> Addr -> W256 -> ByteString -> IO (VM Concrete)
call accounts target value input =
  execute accounts $ Tx.sign 1 Tx.emptyTransaction
    { Tx.gasLimit = 120000000, Tx.toAddr = Just target, Tx.value = value, Tx.txdata = input
    , Tx.nonce = fromIntegral (fromJust (accounts Map.! LitAddr payer).nonce) }

success :: VM Concrete -> ByteString -> Assertion
success vm expected = case vm.result of
  Just (VMSuccess out) -> out @?= ConcreteBuf expected
  other -> assertFailure (show other)

emptyRevert :: VM Concrete -> Assertion
emptyRevert vm = case vm.result of
  Just (VMFailure (Revert out)) -> do
    out @?= ConcreteBuf ""
    assertBool "not an exceptional halt" (vm.state.gas > 0)
    vm.logs @?= []
  other -> assertFailure (show other)

account :: VM Concrete -> Addr -> Contract
account vm addr = vm.env.contracts Map.! LitAddr addr

tests :: TestTree
tests = testGroup "EIP-7997 deterministic factory"
  [ testCase "return exactly 20 bytes; use every bit of the salt and all trailing initcode" $ do
      forM_ vectors $ \(salt, addr) -> do
        vm <- call world factory 0 (word256Bytes salt <> initcode)
        success vm (word160Bytes addr)
        account vm addr @?= runtime deployed
        account vm factory @?= factoryAccount{nonce = Just 2}
        let trailing = initcode <> "\x00"
        LitAddr other <- pure (Concrete.create2Address factory salt trailing)
        assertBool "trailing bytes change the address" (other /= addr)
        next <- call vm.env.contracts factory 0 (word256Bytes salt <> trailing)
        success next (word160Bytes other)
        account next other @?= runtime deployed
        (account next factory).nonce @?= Just 3
  , testCase "a salt alone creates an empty contract; replay cannot overwrite it" $ do
      let salt = word256Bytes 0x42
          addr = 0x9f6765a7be918d7309be868b445da52853466abe
      vm <- call world factory 3 salt
      success vm (word160Bytes addr)
      account vm addr @?= (runtime ""){balance = Lit 3}
      replay <- call vm.env.contracts factory 7 salt
      emptyRevert replay
      account replay addr @?= account vm addr
      account replay factory @?= account vm factory
      (account replay payer).balance @?= Lit 97
  , testCase "existing code alone prevents overwrite, but a prefunded leaf accepts the endowment" $ do
      let input = word256Bytes 0 <> initcode
          addr = zeroSaltAddr
          existing = (runtime "\x00"){balance = Lit 5, nonce = Just 0}
          allocation c = Map.insert (LitAddr addr) c world
      blocked <- call (allocation existing) factory 7 input
      emptyRevert blocked
      account blocked addr @?= existing
      account blocked factory @?= factoryAccount
      let funded = Map.insert (LitAddr factory) factoryAccount{balance = Lit 11} $
            allocation Tx.newAccount{balance = Lit 5}
      vm <- call funded factory 7 input
      success vm (word160Bytes addr)
      account vm addr @?= (runtime deployed){balance = Lit 12}
      account vm factory @?= factoryAccount{nonce = Just 2, balance = Lit 11}
      (account vm payer).balance @?= Lit 93
  , testCase "every short salt exhausts the frame before CREATE2" $
      forM_ [0..31] $ \n -> do
        vm <- call world factory 7 (BS.replicate n 0xaa)
        case vm.result of
          Just (VMFailure OutOfGas{}) -> pure ()
          Just (VMFailure IllegalOverflow) -> pure () -- memory size exceeds uint64
          other -> assertFailure (show other)
        vm.state.gas @?= 0
        vm.state.returndata @?= ConcreteBuf ""
        account vm factory @?= factoryAccount
        (account vm payer).balance @?= Lit 100
        vm.logs @?= []
  , testCase "discard initcode revert data and roll back exceptional or invalid deposits" $
      forM_ [hex "63deadbeef5f526004601cfd", "\xfe", hex "60ef5f5360015ff3"] $ \code -> do
        vm <- call world factory 7 (word256Bytes 1 <> code)
        emptyRevert vm
        account vm factory @?= factoryAccount
        (account vm payer).balance @?= Lit 100
        assertBool "no child" (Map.notMember (Concrete.create2Address factory 1 code) vm.env.contracts)
  , testCase "only the bytes after the salt count toward the 128 KiB initcode limit" $
      forM_ [131072,131073] $ \n -> do
        let code = initcode <> BS.replicate (n - BS.length initcode) 0
        LitAddr addr <- pure (Concrete.create2Address factory 1 code)
        vm <- call world factory 0 (word256Bytes 1 <> code)
        case vm.result of
          Just VMSuccess{} | n == 131072 -> do
            success vm (word160Bytes addr)
            account vm addr @?= runtime deployed
          Just (VMFailure (MaxInitCodeSizeExceeded 131072 (Lit 131073))) | n == 131073 -> do
            vm.state.gas @?= 0
            account vm factory @?= factoryAccount
            assertBool "no child" (Map.notMember (LitAddr addr) vm.env.contracts)
          other -> assertFailure (show other)
  , testCase "runtime code limit: last byte succeeds, next fails inside CREATE2" $ do
      let code n = assembleBytes [OpPush (Lit n), OpPush0, OpReturn]
      LitAddr addr <- pure (Concrete.create2Address factory 0 (code 65536))
      vm <- call world factory 0 (word256Bytes 0 <> code 65536)
      success vm (word160Bytes addr)
      (account vm addr).code @?= RuntimeCode (ConcreteRuntimeCode (BS.replicate 65536 0))
      bad <- call world factory 0 (word256Bytes 0 <> code 65537)
      emptyRevert bad
      account bad factory @?= factoryAccount
  , testCase "no special dispatch at a missing or substituted factory" $ do
      let input = word256Bytes 0 <> initcode
          replacement = runtime (hex "60425f5360015ff3")
      absent <- call (Map.delete (LitAddr factory) world) factory 0 input
      success absent ""
      assertBool "factory absent" (Map.notMember (LitAddr factory) absent.env.contracts)
      other <- call (Map.insert (LitAddr factory) replacement world) factory 0 input
      success other "\x42"
      account other factory @?= replacement
  , callContexts
  , keylessDeployment
  , symbolicSalt
  ]

callContexts :: TestTree
callContexts = testGroup "call context"
  [ testCase "STATICCALL cannot create and returns no data" $ do
      vm <- relay OpStaticcall 0
      success vm ""
      vm.state.stack @?= [0, 0]
      vm.state.returndata @?= ConcreteBuf ""
      account vm factory @?= factoryAccount
      assertBool "no child" (Map.notMember (LitAddr zeroSaltAddr) vm.env.contracts)
  , testCase "DELEGATECALL and CALLCODE use the calling contract as deployer" $
      forM_ [OpDelegatecall, OpCallcode] $ \op -> do
        vm <- relay op 7
        success vm ""
        vm.state.stack @?= [20, 1]
        addr <- delegated vm
        vm.state.returndata @?= ConcreteBuf (word160Bytes addr)
  , testCase "an EIP-7702 delegation deploys from the authority, not the code address" $ do
      let designation = runtime ("\xef\x01\x00" <> word160Bytes factory)
      vm <- call (Map.insert (LitAddr proxy) designation world) proxy 7 input
      addr <- delegated vm
      success vm (word160Bytes addr)
      (account vm proxy).code @?= designation.code
  ]
  where
    input = word256Bytes 0 <> initcode
    proxy = 0x1234
    relay op value = do
      let code = assembleBytes $
            [OpCalldatasize, OpPush0, OpPush0, OpCalldatacopy,
             OpPush0, OpPush0, OpCalldatasize, OpPush0]
            <> [OpCallvalue | op == OpCallcode]
            <> [OpPush (Lit (fromIntegral factory)), OpGas, op, OpReturndatasize, OpStop]
      call (Map.insert (LitAddr proxy) (runtime code) world) proxy value input
    delegated vm = do
      LitAddr addr <- pure (Concrete.create2Address proxy 0 initcode)
      account vm factory @?= factoryAccount
      (account vm proxy).nonce @?= Just 2
      (account vm proxy).balance @?= Lit 0
      account vm addr @?= (runtime deployed){balance = Lit 7}
      assertBool "not factory-derived" (Map.notMember (LitAddr zeroSaltAddr) vm.env.contracts)
      pure addr

-- tests@v21.0.3, test_keyless_deployment_after_fork. The signature fixes
-- both the factory address and a budget too small to buy the new leaf.
keylessDeployment :: TestTree
keylessDeployment = testCase "fixed keyless transaction is admissible but runs out of state gas" $ do
  let deployer = 0x3fab184622dc19b6109349b94811493bf2a45362
      signature = word (BS.replicate 32 0x22)
      tx = Tx.emptyTransaction
        { Tx.txdata = hex "604580600e600039806000f350fe" <> factoryCode
        , Tx.gasLimit = 100000, Tx.txtype = Tx.LegacyTransaction 100000000000
        , Tx.v = 27, Tx.r = signature, Tx.s = signature }
      funded = Tx.newAccount{balance = Lit 10000000000000000}
  Tx.sender tx @?= Just deployer
  Concrete.createAddress deployer 0 @?= LitAddr factory
  vm <- execute (Map.singleton (LitAddr deployer) funded) tx
  case vm.result of
    Just (VMFailure (OutOfGas _ 183600)) -> pure ()
    other -> assertFailure (show other)
  vm.state.gas @?= 0
  assertBool "no factory" (Map.notMember (LitAddr factory) vm.env.contracts)
  account vm deployer @?= Tx.newAccount{nonce = Just 1}

symbolicSalt :: TestTree
symbolicSalt = test "symbolic salt resolves to the matching Amsterdam addresses" $
  withDefaultSolver $ \solver -> do
    let salt = Var "salt"
        input = WriteWord (Lit 0) salt (ConcreteBuf (word256Bytes 0 <> initcode))
        limits = POr (PEq salt (Lit 0)) (PEq salt (Lit maxBound))
        opts = Sym.defaultVeriOpts
    vm <- liftIO $ stToIO $ makeVm (defaultVMOpts @Symbolic)
      { contract = factoryAccount, address = LitAddr factory, calldata = (input, [limits]) }
    paths <- Sym.interpret (Fetch.oracle solver Nothing opts.rpcInfo) opts.iterConf vm
      Sym.runExpr Sym.noopPathHandler
    liftIO $ length paths @?= 2
    forM_ vectors $ \(value, addr) -> do
      case [props | Success props _ (ConcreteBuf out) _ <- paths, out == word160Bytes addr] of
        [props] -> do
          match <- checkSatWithProps solver (PEq salt (Lit value) : props)
          mismatch <- checkSatWithProps solver (PNeg (PEq salt (Lit value)) : props)
          case (match, mismatch) of
            (Cex _, Qed) -> pure ()
            _ -> liftIO $ assertFailure (show (match, mismatch))
        _ -> liftIO $ assertFailure (show paths)

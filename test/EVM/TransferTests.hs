module EVM.TransferTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT)
import Data.Map.Strict qualified as Map
import Data.Word (Word64)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, emptyContract, initialContract, makeVm, resolveLog)
import EVM.Assembler (assembleBytes)
import EVM.Commitments (ConcreteLog(..), concreteLog)
import EVM.Effects (defaultConfig, runApp)
import EVM.Expr qualified as Expr
import EVM.Fetch (noRpcConcreteFetcher)
import EVM.Stepper qualified as Stepper
import EVM.Transaction (initTx)
import EVM.Exec (run)
import EVM.StateGas qualified as StateGas
import EVM.Types

self, recipient :: Expr EAddr
self = LitAddr 0xaa
recipient = LitAddr 0xbb

runtime :: [Op] -> Contract
runtime = initialContract . RuntimeCode . ConcreteRuntimeCode . assembleBytes

deployed :: [Op] -> Bool -> Contract
deployed ops create =
  let base = if create then initialContract (InitCode (assembleBytes ops) mempty) else runtime ops
  in base { balance = Lit 42, storage = ConcreteStore (Map.singleton 1 2) }

execute :: VMOpts Concrete -> IO (VM Concrete)
execute opts = stToIO $ makeVm opts >>= execStateT (run defaultConfig)

success :: VM t -> Assertion
success vm = case vm.result of
  Just VMSuccess{} -> pure ()
  r -> assertFailure (show r)

transferTests :: TestTree
transferTests = testGroup "EIP-7708 ETH logs"
  [ testCase "transaction and CALL logs precede the corresponding LOG0" $ do
      vm <- invoke OpCall 2 log0
      success vm
      receipt vm @?= Right
        [ event 0xcc 0xaa 3, emitted 0xaa, event 0xaa 0xbb 2, emitted 0xbb, emitted 0xaa ]
  , testCase "REVERT discards the transfer and the callee's own logs" $ do
      vm <- invoke OpCall 2 (log0 <> [OpPush0, OpPush0, OpRevert])
      success vm
      receipt vm @?= Right [event 0xcc 0xaa 3, emitted 0xaa, emitted 0xaa]
  , testCase "CALLCODE, DELEGATECALL and zero value do not transfer" $
      forM_ [(OpCallcode,2,0xaa),(OpDelegatecall,0,0xaa),(OpCall,0,0xbb)] $ \(op,value,target) -> do
        vm <- invoke op value log0
        success vm
        receipt vm @?= Right [event 0xcc 0xaa 3, emitted 0xaa, emitted target, emitted 0xaa]
  , testCase "successful precompile call emits a transfer" $ do
      let ops = replicate 4 OpPush0 <> [push 1, push 4, push 1000, OpCall]
      vm <- execute (defaultVMOpts @Concrete)
        { address = self, contract = deployed ops False, gas = 100000, gaslimit = 300000
        , stateGas = 200000, otherContracts = [(LitAddr 4, emptyContract)] }
      success vm
      receipt vm @?= Right [event 0xaa 4 1]
  , testCase "symbolic top-level transfers survive substitution, but not self or zero" $ do
      vm <- stToIO $ makeVm @Symbolic (defaultVMOpts @Symbolic)
        { contract = runtime [], address = self, caller = recipient, origin = recipient
        , value = TxValue, otherContracts = [(recipient, funded)] }
      let logs = (initTx vm).logs
          replay n = concatMap (resolveLog . Expr.substWord TxValue (Lit n)) logs
      logs @?= [TransferLog recipient self TxValue]
      replay 0 @?= []
      traverse concreteLog (replay 1) @?= Right [event 0xbb 0xaa 1]
      resolveLog (TransferLog self self TxValue) @?= []
  , testCase "creation endowment is part of the child rollback snapshot" $
      forM_ [OpCreate, OpCreate2] $ \op -> do
        let ops = [push 0xfe, OpPush0, OpMstore8] <> [OpPush0 | op == OpCreate2]
                  <> [push 1, OpPush0, push 1, op]
        vm <- stToIO $ makeVm @Concrete (defaultVMOpts @Concrete)
          { address = self, contract = deployed ops False, gas = 300000, gaslimit = 300000 }
        end <- runApp $ Stepper.interpret noRpcConcreteFetcher vm Stepper.runFully
        success end
        end.state.stack @?= [0]
        end.logs @?= []
  ]
  where
    push = OpPush . Lit
    receipt vm = traverse concreteLog (reverse vm.logs)
    emitted a = ConcreteLog a [] mempty
    event a b value = ConcreteLog 0xfffffffffffffffffffffffffffffffffffffffe
      [0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef,a,b]
      (word256Bytes value)
    log0 = [OpPush0, OpPush0, OpLog 0]
    funded = (emptyContract :: Contract){balance = Lit 100}
    invoke :: Op -> W256 -> [Op] -> IO (VM Concrete)
    invoke op value child = do
      let caller = LitAddr 0xcc
          code = log0 <> replicate 4 OpPush0 <> [push value | op /= OpDelegatecall]
               <> [push 0xbb, push 50000, op] <> log0
      vm <- stToIO $ makeVm @Concrete (defaultVMOpts @Concrete)
        { contract = runtime code, otherContracts = [(caller, funded), (recipient, runtime child)]
        , caller, origin = caller, address = self, value = Lit 3, gas = 150000, gaslimit = 150000 }
      stToIO $ execStateT (run defaultConfig) (initTx vm)

tests :: TestTree
tests = testGroup "Amsterdam transfers"
  [ transferTests
  , testGroup "EIP-8246 SELFDESTRUCT"
    [ testCase "self-beneficiary preserves balance, clearing only fresh contracts" $
        forM_ [True, False] $ \create -> do
          let contract = deployed [OpAddress, OpSelfdestruct] create
          vm <- execute (defaultVMOpts @Concrete)
            { contract, create, address = self, gas = 5002, gaslimit = 5002 }
          success vm
          vm.state.gas @?= 0
          vm.logs @?= []
          let retained = vm.env.contracts Map.! self
          retained.balance @?= Lit 42
          retained.code @?= if create then emptyContract.code else contract.code
          retained.storage @?= if create then ConcreteStore mempty else contract.storage
          retained.nonce @?= Just 0
    , testCase "ADDRESS is a known self-beneficiary at a symbolic entrypoint" $ do
        let address = SymAddr "entrypoint"
            contract = (deployed [OpAddress, OpSelfdestruct] False :: Contract) { balance = TxValue }
        vm <- stToIO $ makeVm @Symbolic (defaultVMOpts @Symbolic)
          { contract, address } >>= execStateT (run defaultConfig)
        success vm
        let retained = vm.env.contracts Map.! address
        retained.balance @?= TxValue
        retained.code @?= contract.code
        vm.logs @?= []
    , testCase "symbolic balance survives clearing without a conditional burn" $ do
        let contract = (deployed [OpAddress, OpSelfdestruct] True :: Contract) { balance = TxValue }
        vm <- stToIO $ makeVm @Symbolic (defaultVMOpts @Symbolic)
          { contract, create = True, address = self } >>= execStateT (run defaultConfig)
        success vm
        let retained = vm.env.contracts Map.! self
        retained.balance @?= TxValue
        retained.storage @?= ConcreteStore mempty
        retained.code @?= emptyContract.code
        vm.logs @?= []
    , testCase "cold new beneficiary pays both charges, warm existing only base" $ do
        let fresh = (emptyContract :: Contract){balance = Lit 7}
        forM_ [(False, 17003, 183600), (True, 5003, 0)] $ \(existing, gas, stateGas) -> do
          vm <- execute (sweep gas stateGas)
            { otherContracts = [(recipient, if existing then fresh else emptyContract)]
            , txAccessList = if existing then Map.singleton recipient [] else mempty }
          success vm
          vm.state.gas @?= 0
          vm.state.reservoir.left @?= 0
          (vm.env.contracts Map.! recipient).balance @?= if existing then Lit 49 else Lit 42
          assertBool "no remaining funds" $ Map.notMember self vm.env.contracts
    , testCase "beneficiary read follows the independent gas check" $ do
        vm <- execute (sweep 8002 183600)
        case vm.result of
          Just (VMFailure OutOfGas{}) -> pure ()
          r -> assertFailure (show r)
    , testCase "failed sweep restores state gas" $
        forM_ [(17002, 183601), (17003, 183599)] $ \(gas, stateGas) -> do
          vm <- execute (sweep gas stateGas) { otherContracts = [(recipient, emptyContract)] }
          case vm.result of
            Just (VMFailure OutOfGas{}) -> pure ()
            r -> assertFailure (show r)
          vm.state.reservoir @?= StateGas.open stateGas
          vm.logs @?= []
    , testCase "a coinbase tip after the sweep is not destroyed" $ do
        vm <- execute (sweep 17003 183600)
          { otherContracts = [(recipient, emptyContract)], coinbase = self, priorityFee = 1 }
        success vm
        let retained = vm.env.contracts Map.! self
        retained.balance @?= Lit 200603
        retained.code @?= emptyContract.code
        retained.nonce @?= Just 0
        retained.storage @?= ConcreteStore mempty
    ]
  ]
  where
    sweep :: Word64 -> Word64 -> VMOpts Concrete
    sweep gas stateGas = (defaultVMOpts @Concrete)
      { contract = deployed [OpPush (Lit 0xbb), OpSelfdestruct] True
      , create = True, address = self, gas, stateGas, gaslimit = gas + stateGas }

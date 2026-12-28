module EVM.CodeSizeTests (tests) where

import Control.Monad (filterM, forM_)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.ST (stToIO)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (amsterdamCodeSize, initCodeLimit, defaultVMOpts, initialContract, makeVm, opslen)
import EVM.Assembler (assembleBytes)
import EVM.Effects qualified as Effects
import EVM.Equivalence (EqIssues(..), equivalenceCheck)
import EVM.FeeSchedule (feeSchedule)
import EVM.Fetch qualified as Fetch
import EVM.Sign qualified as Sign
import EVM.Solvers (checkSatWithProps)
import EVM.Stepper qualified as Stepper
import EVM.SymExec qualified as Sym
import EVM.Test.Helpers (assertBoolM, test, withDefaultSolver)
import EVM.Transaction qualified as Tx
import EVM.Types

tests :: TestTree
tests = testGroup "EIP-7954 code limits"
  [ testCase "default runtime and derived initcode bounds" $ do
      (defaultVMOpts @Concrete).maxCodeSize @?= 65536
      (defaultVMOpts @Symbolic).maxCodeSize @?= 65536
      initCodeLimit amsterdamCodeSize @?= 131072
      initCodeLimit 129 @?= 258
      initCodeLimit maxBound @?= maxBound
  , testGroup "testing override" [boundaries 129]
  , boundaries 65536
  , test "creation equivalence checks total length before the identity shortcut" $ withDefaultSolver $ \solver -> do
      let code = BS.replicate 131072 0
          check bs args = equivalenceCheck solver Nothing bs bs Sym.defaultVeriOpts (ConcreteBuf args, []) True
      exact <- check code ""
      assertBoolM "at limit" (exact == mempty)
      forM_ [(code, "x"), (code <> "x", "")] $ \(bs, args) -> do
        tooLarge <- check bs args
        assertBoolM "expected invalid creation input" (any (isError . fst) tooLarge.res)
  , test "symbolic constructor arguments share the initcode allowance" $ withDefaultSolver $ \solver -> do
      let args = AbstractBuf "constructor"
          cd = (args, [Lit 1 .<= BufLength args])
      vm <- liftIO $ stToIO $ Sym.abstractVM cd (BS.replicate 131071 0) Nothing True
      forM_ [0,1,2] $ \size -> do
        result <- checkSatWithProps solver ((BufLength args .== Lit size) : vm.constraints)
        assertBoolM (show (size,result)) (if size == 1 then isCex result else isQed result)
  , test "symbolic initcode jumps above 0xffff" $ withDefaultSolver $ \solver ->
      forM_ [OpJump, OpJumpi] $ \jump -> do
        -- A nonliteral target is either 65536 or 65537. The low two
        -- bytes alone would wrongly direct both to invalid locations.
        let prefix = assembleBytes $ [push 1 | jump == OpJumpi] <>
              [OpCallvalue, push 1, OpAnd, push 65536, OpAdd, jump]
            code = prefix <> BS.replicate (65536 - BS.length prefix) 0 <> "\x5b\x5b\x00"
        vm <- liftIO $ stToIO $ Sym.loadSymVM (InitCode code mempty) TxValue (mempty, []) True
        let opts = Sym.defaultVeriOpts
        paths <- Sym.interpret (Fetch.oracle solver Nothing opts.rpcInfo) opts.iterConf vm
                    Sym.runExpr Sym.noopPathHandler
        feasible <- filterM (fmap (not . isQed) . checkSatWithProps solver . Sym.extractProps) paths
        let succeeded Success{} = True
            succeeded _ = False
        assertBoolM (show jump <> " did not reach both destinations: " <> show (length paths))
          (length feasible == 2 && all succeeded feasible)
  ]

push :: W256 -> Op
push = OpPush . Lit

boundaries :: W256 -> TestTree
boundaries limit = testGroup (show limit)
  [ testCase "transaction initcode length is checked at admission" $
      forM_ [2*limit - 1, 2*limit, 2*limit + 1] $ \n -> do
        let tx = Tx.sign 1 Tx.emptyTransaction
              { Tx.gasLimit = 16000000, Tx.txdata = BS.replicate (fromIntegral n) 0 }
            ctx = Tx.TxContext 1 feeSchedule limit 0 1 30000000 30000000 0
            sender = LitAddr (fromJust (Sign.deriveAddr 1))
            result = Tx.validateTransaction ctx (Map.singleton sender Tx.newAccount) tx
        if n <= 2*limit
          then fmap (.origin) result @?= Right (fromJust (Sign.deriveAddr 1))
          else result @?= Left Tx.InitCodeTooLarge
  , testCase "transaction code deposit includes the last permitted byte" $
      forM_ [limit - 1, limit, limit + 1] $ \n -> do
        result <- runCode limit True (deploy n)
        case result.result of
          Just (VMSuccess (ConcreteBuf bytes)) | n <= limit -> fromIntegral (BS.length bytes) @?= n
          Just (VMFailure (MaxCodeSizeExceeded cap actual)) | n > limit -> (cap, actual) @?= (limit,n)
          other -> assertFailure (show other)
  , testGroup "nested creation" $ map (nested limit) [OpCreate, OpCreate2]
  ]

deploy :: W256 -> ByteString
deploy n = assembleBytes [push n, push 0, OpReturn]

nested :: W256 -> Op -> TestTree
nested limit opcode = testGroup (show opcode)
  [ testCase "excess initcode faults the parent" $
      forM_ [2*limit - 1, 2*limit, 2*limit + 1, maxBound] $ \n -> do
        vm <- runCode limit False (createCode "" n)
        case vm.result of
          Just VMSuccess{} | n <= 2*limit -> case vm.state.stack of
            [addr] -> assertBool "creation succeeded" (addr /= 0)
            other -> assertFailure ("expected one address, got " <> show other)
          Just (VMFailure (MaxInitCodeSizeExceeded bound (Lit size))) | n > 2*limit ->
            (bound, size, vm.state.gas) @?= (2*limit, n, 0)
          other -> assertFailure (show other)
  , testCase "excess runtime fails only the child" $
      forM_ [limit - 1, limit, limit + 1] $ \n -> do
        let initcode = deploy n
        vm <- runCode limit False (createCode initcode (fromIntegral (BS.length initcode)))
        case (vm.result, vm.state.stack) of
          (Just VMSuccess{}, [address]) -> do
            (address == 0) @?= (n > limit)
            if n > limit then vm.state.returndata @?= mempty
            else do
              let created = vm.env.contracts Map.! LitAddr (fromIntegral address)
              fromIntegral (opslen created.code) @?= n
          other -> assertFailure (show other)
  ]
  where
    createCode bytes size = assembleBytes $
      [push (word (bytes <> BS.replicate (32 - BS.length bytes) 0)), push 0, OpMstore]
      <> [push 123 | opcode == OpCreate2]
      <> [push size, push 0, push 0, opcode, OpStop]

runCode :: W256 -> Bool -> ByteString -> IO (VM Concrete)
runCode limit creation bytes = do
  let code = if creation then InitCode bytes mempty else RuntimeCode (ConcreteRuntimeCode bytes)
  vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
    { contract = initialContract code, maxCodeSize = limit, create = creation
    , gas = 10000000, stateGas = 101000000, gaslimit = 111000000 }
  Effects.runApp $ Stepper.interpret Fetch.noRpcConcreteFetcher vm Stepper.runFully

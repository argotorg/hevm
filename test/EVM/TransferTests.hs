module EVM.TransferTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT)
import Data.Map.Strict qualified as Map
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
  ]

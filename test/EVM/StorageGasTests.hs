module EVM.StorageGasTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT)
import Data.Map.Strict qualified as Map
import Data.Typeable (Typeable)
import Data.Word (Word64)
import Optics.Core ((%), set)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, initialContract, makeVm)
import EVM.Assembler (assembleBytes)
import EVM.Effects (defaultConfig)
import EVM.Exec (run)
import EVM.StateGas qualified as StateGas
import EVM.Types

runtime :: [Op] -> Contract
runtime = initialContract . RuntimeCode . ConcreteRuntimeCode . assembleBytes

execute :: (VMOps t, Typeable t) => VMOpts t -> [Operand t] -> IO (VM t)
execute opts stack = stToIO $ do
  vm <- makeVm opts
  execStateT (run defaultConfig) (set (#state % #stack) stack vm)

success :: VM t -> Assertion
success vm = case vm.result of
  Just (VMSuccess _) -> pure ()
  other -> assertFailure ("expected success, got " <> show other)

outOfGas :: VM Concrete -> Assertion
outOfGas vm = case vm.result of
  Just (VMFailure OutOfGas{}) -> vm.state.gas @?= 0
  other -> assertFailure ("expected out of gas, got " <> show other)

storageOpts :: [Op] -> W256 -> Word64 -> Word64 -> VMOpts Concrete
storageOpts ops original gas stateGas =
  let store = ConcreteStore (Map.singleton 0 original)
  in (defaultVMOpts @Concrete)
       { contract = (runtime ops) { storage = store, origStorage = store }
       , gas, stateGas, gaslimit = gas + stateGas }

tests :: TestTree
tests = testGroup "Amsterdam storage and account gas"
  [ testCase "stipend sentry excludes the reservoir even on a warm no-op" $
      forM_ [(False, 2200), (True, 100)] $ \(warm, cost) -> do
        let opts = storageOpts [OpSstore] 1 2301 97920
            setup = opts { txAccessList = if warm then Map.singleton opts.address [0] else mempty }
        outOfGas =<< execute setup { gas = 2300 } [0, 1]
        vm <- execute setup [0, 1]
        success vm
        vm.state.gas @?= 2301 - cost
        vm.state.reservoir @?= StateGas.open 97920
  , testCase "SSTORE checks static context before stack and gas" $ do
      vm <- stToIO $ makeVm (storageOpts [OpSstore] 0 0 97920)
      let step = stToIO . execStateT (run defaultConfig)
      static <- step (set (#state % #callEnv % #static) True vm)
      case static.result of
        Just (VMFailure StateChangeWhileStatic) -> pure ()
        other -> assertFailure ("expected static violation, got " <> show other)
      short <- step vm
      case short.result of
        Just (VMFailure StackUnderrun) -> pure ()
        other -> assertFailure ("expected stack underflow, got " <> show other)
  , testCase "SSTORE checks gas before fetching original storage from RPC" $ do
      let opts = storageOpts [OpSstore] 0 2300 97920
          remote = set #contract ((runtime [OpSstore]) { external = True }) opts
      outOfGas =<< execute remote [0, 2]
      pending <- execute @Concrete remote { gas = 5000, gaslimit = 102920 } [0, 2]
      case pending.result of
        Just (HandleEffect (Query (PleaseFetchSlot _ 0 continue))) -> do
          vm <- stToIO $ execStateT (continue 1 >> run defaultConfig) pending
          success vm
          vm.state.gas @?= 0
          vm.state.reservoir @?= StateGas.open 97920
        other -> assertFailure ("expected slot query, got " <> show other)
  ]

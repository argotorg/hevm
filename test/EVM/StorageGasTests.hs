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

import EVM (accessConcreteStorage, cheatCode, consoleAddr, defaultVMOpts, emptyContract, initialContract, makeVm)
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

-- Preload the operands to measure only the SSTOREs. Check gross gas and
-- refunds independently, before the refund cap can mask a wrong amount.
checkWrites :: W256 -> [W256] -> Word64 -> Word64 -> Word64 -> Assertion
checkWrites original values cost stateCost refund = do
  let opts = storageOpts (replicate (length values) OpSstore) original 50000 97920
  vm <- execute opts (concatMap (\v -> [0, v]) values)
  success vm
  vm.state.gas @?= 50000 - cost
  vm.state.reservoir.left @?= 97920 - stateCost
  vm.state.reservoir.spill @?= 0
  sum (map snd vm.tx.subState.refunds) @?= refund
  let c = vm.env.contracts Map.! opts.address
  accessConcreteStorage c.storage 0 @?= last values
  accessConcreteStorage c.origStorage 0 @?= original

tests :: TestTree
tests = testGroup "Amsterdam storage and account gas"
  [ testCase "SLOAD and SSTORE warm the same key, not adjacent keys" $ do
      let opts = storageOpts [OpSload, OpPop, OpSstore, OpSload, OpPop, OpSload] 5 14404 0
      vm <- execute opts [0, 0, 9, 0, 1]
      success vm
      vm.state.stack @?= [0]
      vm.state.gas @?= 0
      outOfGas =<< execute (storageOpts [OpSload] 0 2099 97920) [0]
  , testCase "stipend sentry excludes the reservoir even on a warm no-op" $
      forM_ [(False, 2100), (True, 100)] $ \(warm, cost) -> do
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
      pending <- execute @Concrete remote { gas = 12100, gaslimit = 110020 } [0, 2]
      case pending.result of
        Just (HandleEffect (Query (PleaseFetchSlot _ 0 continue))) -> do
          vm <- stToIO $ execStateT (continue 1 >> run defaultConfig) pending
          success vm
          vm.state.gas @?= 0
          vm.state.reservoir @?= StateGas.open 97920
        other -> assertFailure ("expected slot query, got " <> show other)
  , testCase "new slot requires execution gas before drawing state gas" $ do
      let opts = storageOpts [OpSstore] 0 12100 97920
      outOfGas =<< execute opts { gas = 12099, stateGas = 97921 } [0, 1]
      outOfGas =<< execute opts { stateGas = 97919 } [0, 1]
      forM_ [(12100, 97920), (110020, 0), (50000, 60020)] $ \(gas, stateGas) -> do
        vm <- execute @Concrete opts { gas, stateGas } [0, 1]
        success vm
        vm.state.gas @?= 0
        vm.state.reservoir.left @?= 0
        vm.state.reservoir.spill @?= 97920 - stateGas
  , testCase "zero original: dirty writes, restoration, and reallocation" $ do
      checkWrites 0 [0] 2100 0 0
      checkWrites 0 [1, 1, 2] 12300 97920 0
      checkWrites 0 [1, 2, 0, 0] 12400 0 10000
      checkWrites 0 [1, 0, 2] 22300 97920 10000
  , testCase "nonzero original: reverse every clear on reuse, refund every restore" $ do
      checkWrites 1 [0, 0] 12200 0 11616
      checkWrites 1 [0, 2] 12200 0 0
      checkWrites 1 [0, 1] 12200 0 10000
      checkWrites 1 [2, 3, 0, 2, 0] 12500 0 11616
      checkWrites 1 [2, 1, 3, 1] 22400 0 20000
  , testCase "reusing one cleared slot leaves another slot's refund intact" $ do
      let store = ConcreteStore (Map.fromList [(0, 1), (1, 2)])
          opts = storageOpts (replicate 3 OpSstore) 1 26501 0
          c = opts.contract { storage = store, origStorage = store }
      vm <- execute (set #contract c opts) [0, 0, 1, 0, 0, 3]
      success vm
      vm.state.gas @?= 2201
      vm.tx.subState.refunds @?= [(opts.address, 11616)]
  , testCase "GAS increases on an immediate spill repayment" $ do
      let ops = [OpSstore, OpGas, OpPush0, OpPush0, OpSstore, OpGas]
      vm <- execute (storageOpts ops 0 100000 30000) [0, 1]
      success vm
      vm.state.stack @?= [87792, 19978]
      vm.state.reservoir @?= StateGas.open 30000
      vm.burned @?= 12208
  , testCase "symbolic GAS ordering restarts only across a possible state refill" $ do
      let check original current new refill = do
            let ops = [OpSstore, OpGas, OpPop, OpSstore, OpGas, OpGas]
                opts = storageOpts ops original 0 0
                g = Gas ""
            vm <- execute (defaultVMOpts @Symbolic) { contract = opts.contract }
                    [Lit 0, current, Lit 0, new]
            success vm
            vm.state.stack @?= [g 3, g 2]
            vm.constraints @?= PGT (g 2) (g 3) : [PGT (g 1) (g 2) | not refill]
      check 0 (Lit 1) (Lit 0) True
      check 0 (Var "value") (Var "new") True
      check 0 (Lit 0) (Lit 0) False
      check 0 (Lit 1) (Lit 2) False
      check 1 (Lit 2) (Lit 0) False
  , testCase "child restoration repays the caller only on successful return" $
      forM_ [False, True] $ \reverts -> do
        let parent = runtime
              [ OpPush (Lit 1), OpPush0, OpSstore, OpGas
              , OpPush0, OpPush0, OpPush0, OpPush0, OpPush (Lit 0x42)
              , OpPush (Lit 500000), OpDelegatecall, OpGas ]
            child = runtime $ [OpPush0, OpPush0, OpSstore]
                           <> (if reverts then [OpPush0, OpPush0, OpRevert] else [])
            otherContracts = [(LitAddr 0x42, child)]
            g = Gas ""
        vm <- execute @Concrete (defaultVMOpts @Concrete)
            { contract = parent, otherContracts, gas = 150000, gaslimit = 150000 } []
        success vm
        vm.state.stack @?= if reverts then [36849, 0, 39973] else [134773, 1, 39973]
        vm.state.reservoir.spill @?= if reverts then 97920 else 0
        sum (map snd vm.tx.subState.refunds) @?= if reverts then 0 else 10000
        sym <- execute (defaultVMOpts @Symbolic) { contract = parent, otherContracts } []
        success sym
        sym.state.stack @?= [g 2, if reverts then Lit 0 else Lit 1, g 1]
        sym.constraints @?= [PGT (g 1) (g 2) | reverts]
  , accountTests
  ]

accountOpts :: [Op] -> Word64 -> VMOpts Concrete
accountOpts ops gas = (defaultVMOpts @Concrete)
  { contract = runtime ops, gas, gaslimit = gas }

accountTests :: TestTree
accountTests = testGroup "EIP-8038 account reads"
  [ testCase "empty accounts and precompiles pay for every read, even a zero-byte copy" $
      forM_ [(0xdead, False, 3000), (0xdead, True, 100), (4, False, 100)] $ \(addr, warm, cost) ->
        forM_ [ (OpBalance, [], 0, [0]), (OpExtcodehash, [], 0, [0])
              , (OpExtcodesize, [], 100, [0]), (OpExtcodecopy, [maxBound, 0, 0], 100, [])
              ] $ \(op, args, extra, result) -> do
          let target = LitAddr addr
              opts gas = (accountOpts [op] gas)
                { txAccessList = if warm then Map.singleton target [] else mempty
                , otherContracts = [(target, emptyContract)] }
              operands = fromIntegral addr : args
          outOfGas =<< execute (opts (cost + extra - 1)) operands
          vm <- execute (opts (cost + extra)) operands
          success vm
          (vm.state.gas, vm.state.stack, vm.state.memorySize) @?= (0, result, 0)
  , testCase "BALANCE warms a funded EOA for EXTCODESIZE and EXTCODEHASH" $ do
      let ops = [OpBalance, OpPop, OpExtcodesize, OpPop, OpExtcodehash]
          opts = (accountOpts ops (3000 + 2 + 200 + 2 + 100))
            { otherContracts = [(LitAddr 0xdead, set #balance (Lit 1) emptyContract)] }
      vm <- execute opts [0xdead, 0xdead, 0xdead]
      success vm
      vm.state.gas @?= 0
      vm.state.stack @?= [keccak' mempty]
  , testCase "EXTCODECOPY pays per word and expands memory before fetching code" $ do
      let args = [0xdead, 0, 0, 33]
      outOfGas =<< execute (accountOpts [OpExtcodecopy] 3111) args
      forM_ [(False, 3112), (True, 212)] $ \(warm, cost) -> do
        let opts = (accountOpts [OpExtcodecopy] cost)
              { txAccessList = if warm then Map.singleton (LitAddr 0xdead) [] else mempty
              , otherContracts = [(LitAddr 0xdead, emptyContract)] }
        vm <- execute opts args
        success vm
        (vm.state.gas, vm.state.memorySize) @?= (0, 64)
  , testCase "EXTCODE operations share warmth but never resolve a designation" $ do
      let indicator = "\xef\x01\x00" <> word160Bytes 0xbeef
          authority = initialContract (RuntimeCode (ConcreteRuntimeCode indicator))
          ops = [OpExtcodecopy, OpExtcodesize, OpPop, OpExtcodehash, OpPush0, OpMload]
          opts = (accountOpts ops (3106 + 200 + 2 + 100 + 2 + 3))
            { otherContracts = [(LitAddr 0xdead, authority)] }
      vm <- execute opts [0xdead, 0, 0, 23, 0xdead, 0xdead]
      success vm
      vm.state.gas @?= 0
      vm.state.stack @?= [word (padRight 32 indicator), keccak' indicator]
      assertBool "delegate should remain cold" (LitAddr 0xbeef `notElem` vm.tx.subState.accessedAddresses)
  , testCase "EXTCODESIZE charges and warms hevm's synthetic contracts" $
      forM_ [cheatCode, consoleAddr] $ \target -> do
        LitAddr addr <- pure target
        let ops = [OpExtcodesize, OpPop, OpExtcodesize]
        vm <- execute (accountOpts ops 3302) [fromIntegral addr, fromIntegral addr]
        success vm
        vm.state.gas @?= 0
        vm.state.stack @?= [1]
  ]

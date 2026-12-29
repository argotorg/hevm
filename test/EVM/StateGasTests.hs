module EVM.StateGasTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Word (Word8, Word64)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, exec1, initialContract, makeVm)
import EVM.Assembler (assembleBytes)
import EVM.Effects (defaultConfig, runApp)
import EVM.Fetch (noRpcConcreteFetcher)
import EVM.StateGas
import EVM.Stepper qualified as Stepper
import EVM.Types

tests :: TestTree
tests = testGroup "State gas"
  [ callTests
  , createTests
  , testCase "charge across the reservoir boundary or fail atomically" $ do
      let meter = open 4000
      charge 4001 0 meter @?= Nothing
      charge 4002 1 meter @?= Nothing
      Just (gas, m) <- pure (charge 4001 1 meter)
      (gas, m.left, m.spill) @?= (0, 0, 1)
      credit 4001 m @?= (1, meter)
      Just (remaining, full) <- pure (charge maxBound maxBound meter)
      (remaining, full.left, full.spill) @?= (4000, 0, maxBound - 4000)
  , testCase "refund spill first; protect committed state on rollback" $ do
      Just (gas, m) <- pure (charge 120 300 (open 50))
      gas @?= 230
      let (paid, m') = credit 60 m
      (paid, m'.spill, m'.left) @?= (60, 10, 0)
      let baseline = commit m'
      Just (_, sub) <- pure (charge 40 290 baseline)
      restore sub @?= (40, baseline)
      settle 450 0 0 290 baseline @?= Settlement 160 100 60
  , testCase "a child can release state paid for by its caller" $ do
      Just (_, parent) <- pure (charge 110 100 (open 80))
      let (paid, sub) = credit 110 (child parent)
      paid @?= 0
      sub.left @?= 110
      merge parent sub @?= (30, open 80)
      restore sub @?= (0, child parent)
  , testCase "child spill is refundable by the parent" $ do
      let m = open 30
      Just (0, sub) <- pure (charge 100 70 (child m))
      let (paid, merged) = merge m sub
      paid @?= 0
      credit 100 merged @?= (70, m)
  , testCase "refund cap and calldata floor do not discount block gas" $ do
      Just (gas, m) <- pure (charge 140000 200000 (open 130000))
      settle 430000 0 100000 gas m @?= Settlement 192000 100000 140000
      settle 430000 200000 100000 gas m @?= Settlement 200000 200000 140000
  ]

runVM :: VM Concrete -> IO (VM Concrete)
runVM vm = runApp $ Stepper.interpret noRpcConcreteFetcher vm Stepper.runFully

callVM :: Word8 -> W256 -> W256 -> Word64 -> Word64 -> IO (VM Concrete)
callVM op target value gas stateGas = do
  let empty = initialContract . RuntimeCode . ConcreteRuntimeCode
  vm <- stToIO $ makeVm @Concrete (defaultVMOpts @Concrete)
    { address = LitAddr 0x101
    , contract = (empty (BS.singleton op)){balance = Lit 10}
    , otherContracts = [(LitAddr (fromIntegral target), empty "")]
    , gas, stateGas, gaslimit = gas + stateGas
    }
  pure (vm { state = vm.state { stack = [maxBound, target, value, 0, 0, 0, 0] } } :: VM Concrete)

callTests :: TestTree
callTests = testGroup "CALL state gas"
  [ testCase "price a missing recipient before applying 63/64 and the stipend" $ do
      forM_ [0, 120000, 183600] $ \reserve -> do
        let gas = 14300 + 183600 - reserve + 6400
        vm <- callVM 0xf1 0x102 1 gas reserve
        childVM <- stToIO $ execStateT (exec1 defaultConfig) vm
        childVM.state.gas @?= 6300 + 2300
        childVM.state.reservoir.left @?= 0
        end <- runVM childVM
        end.state.stack @?= [1]
        end.state.gas @?= 6400 + 2300
        (end.env.contracts Map.! LitAddr 0x102).balance @?= Lit 1
  , testCase "a stipend cannot pay for account creation" $ do
      end <- runVM =<< callVM 0xf1 0x102 1 14300 183599
      case end.result of
        Just (VMFailure OutOfGas{}) -> end.state.reservoir @?= open 183599
        r -> assertFailure (show r)
  , testCase "balance failure returns the leaf charge including spill" $ do
      end <- runVM =<< callVM 0xf1 0x102 11 200000 80000
      end.state.stack @?= [0]
      end.state.gas @?= 200000 - 12000
      end.state.reservoir @?= open 80000
  , testCase "CALLCODE does not buy the target account" $ do
      end <- runVM =<< callVM 0xf2 0x102 1 14300 0
      end.state.stack @?= [1]
      end.state.gas @?= 2300
  , testCase "a failing precompile returns the leaf charge" $ do
      -- Point evaluation rejects an empty input and burns the grant.
      end <- runVM =<< callVM 0xf1 10 1 17800 183600
      end.state.stack @?= [0]
      end.state.gas @?= 100
      end.state.reservoir @?= open 183600
  ]

createTests :: TestTree
createTests = testGroup "Creation state gas" [cases OpCreate, cases OpCreate2]
  where
    cases op = testGroup (show op)
      [ testCase "new leaf, initcode, hash and one deposited byte" $ do
          vm <- deploy op [OpPush (Lit 1), OpPush0, OpReturn] 6400 (183600 + 1530)
          assertBool "address" (vm.state.stack /= [0])
          vm.state.reservoir.left @?= 0
          -- PUSH1, PUSH0, memory expansion and one word of hashing.
          vm.state.gas @?= 6400 - 3 - 2 - 3 - 6
      , testCase "revert restores leaf cost, including spill" $ do
          vm <- deploy op [OpPush0, OpPush0, OpRevert] 7400 182600
          vm.state.stack @?= [0]
          vm.state.reservoir @?= open 182600
          vm.state.gas @?= 7400 - 4
      , testCase "exception burns child grant but restores the leaf" $ do
          vm <- deploy op [OpInvalid] 7400 182600
          vm.state.stack @?= [0]
          vm.state.gas @?= 1000 + 100
          vm.state.reservoir @?= open 182600
      , testCase "failed deposit rolls back all state gas" $ do
          vm <- deploy op [OpPush (Lit 1), OpPush0, OpReturn] 64 183600
          vm.state.stack @?= [0]
          vm.state.gas @?= 1
          vm.state.reservoir @?= open 183600
      ]
    deploy :: Op -> [Op] -> Word64 -> Word64 -> IO (VM Concrete)
    deploy op initOps budget stateGas = do
      let bytes = assembleBytes initOps
          len = BS.length bytes
          code = assembleBytes $
            [OpPush (Lit (word (bytes <> BS.replicate (32-len) 0))), OpPush0, OpMstore]
            <> [OpPush0 | op == OpCreate2]
            <> [OpPush (Lit (fromIntegral len)), OpPush0, OpPush0, op, OpStop]
          -- Stack and MSTORE with expansion: 18, plus a salt for CREATE2.
          gas = budget + 18 + 12000 + 2 + if op == OpCreate2 then 2 + 6 else 0
      vm <- stToIO $ makeVm @Concrete (defaultVMOpts @Concrete)
        { address = LitAddr 0x101, contract = initialContract (RuntimeCode (ConcreteRuntimeCode code))
        , gas, stateGas, gaslimit = gas + stateGas }
      end <- runVM vm
      case end.result of
        Just VMSuccess{} -> pure end
        other -> assertFailure (show other)

module EVM.SlotNumberTests (tests) where

import Control.Exception (ErrorCall, try)
import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT, liftIO)
import Data.Aeson (Value(..), decode, encode, object, (.=))
import Data.Bits (bit)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Data.Map.Strict qualified as Map
import Data.Typeable (Typeable)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, exec1, initialContract, makeVm)
import EVM.Assembler (assembleBytes)
import EVM.CexReplay (eqReplayVmOpts)
import EVM.Effects (defaultConfig)
import EVM.Exec (run)
import EVM.Fetch qualified as Fetch
import EVM.Format (formatExpr)
import EVM.Invariant (stateKey)
import EVM.Op (getOp, intToOpName, opString)
import EVM.Solvers (checkSatWithProps)
import EVM.SymExec.Cex (defaultSymbolicValues, subModel)
import EVM.Test.Helpers (assertBoolM, hex, test, withDefaultSolver)
import EVM.Types

maxSlot :: W256
maxSlot = bit 64 - 1

stepSlot :: (VMOps t, Typeable t) => VMOpts t -> IO (VM t)
stepSlot opts = stToIO $ do
  vm <- makeVm opts { contract = initialContract (RuntimeCode (ConcreteRuntimeCode "\x4b")) }
  execStateT (exec1 defaultConfig) vm

tests :: TestTree
tests = testGroup "SLOTNUM"
  [ testCase "opcode encoding, disassembly and expression formatting" $ do
      assembleBytes [OpSlotnum] @?= "\x4b"
      getOp 0x4b @?= OpSlotnum
      opString (0 :: Int, OpSlotnum) @?= "00 SLOTNUM"
      intToOpName 0x4b @?= "SLOTNUM"
      formatExpr SlotNumber @?= "SlotNumber"
  , testCase "push the block slot, not timestamp or number, for exactly two gas" $ do
      let opts = (defaultVMOpts @Concrete) { gas = 2, timestamp = Lit 123, number = Lit 456 }
      opts.slotNumber @?= Lit 0
      forM_ [0, 1, bit 32, maxSlot] $ \slot -> do
        vm <- stepSlot opts { slotNumber = Lit slot }
        vm.state.stack @?= [slot]
        vm.state.gas @?= 0
        vm.state.pc @?= 1
      short <- stepSlot @Concrete opts { gas = 1 }
      case short.result of
        Just (VMFailure OutOfGas{}) -> pure ()
        r -> assertFailure ("expected out of gas, got " <> show r)
      bad <- try @ErrorCall $ stepSlot opts { slotNumber = Lit (bit 64) }
      assertBool "oversized slot in VMOpts" (isLeft bad)
  , testCase "the 1024th push succeeds and the next fails" $ do
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
        { contract = initialContract (RuntimeCode (ConcreteRuntimeCode (BS.replicate 1025 0x4b))) }
      end <- stToIO $ execStateT (run defaultConfig) vm
      case end.result of
        Just (VMFailure StackLimitExceeded) -> end.state.pc @?= 1024
        r -> assertFailure ("expected stack overflow, got " <> show r)
  , testCase "initcode and nested STATICCALL share the same slot" $ do
      let callee = initialContract (RuntimeCode (ConcreteRuntimeCode (hex "4b5f5260205ff3")))
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
        { contract = initialContract (InitCode (hex "60205f5f5f61adad5afa504b60205260405ff3") mempty)
        , create = True, otherContracts = [(LitAddr 0xadad, callee)], slotNumber = Lit maxSlot }
      end <- stToIO $ execStateT (run defaultConfig) vm
      case end.result of
        Just (VMSuccess out) -> out @?= ConcreteBuf (word256Bytes maxSlot <> word256Bytes maxSlot)
        r -> assertFailure ("expected success, got " <> show r)
  , testCase "invariant pruning preserves constraints on readable slots" $ do
      vm <- stepSlot (defaultVMOpts @Symbolic)
      let key n = stateKey vm { constraints = [PEq SlotNumber (Lit n)] }
      assertBool "distinct slot constraints" (key 1 /= key 2)
  , test "symbolic slots are uint64 and replay the same model" $
      withDefaultSolver $ \solver -> do
        vm <- liftIO $ stepSlot (defaultVMOpts @Symbolic)
        liftIO $ vm.state.stack @?= [SlotNumber]
        liftIO $ defaultSymbolicValues (Right SlotNumber) @?= Right (Lit 0)
        custom <- liftIO $ stepSlot (defaultVMOpts @Symbolic) { slotNumber = Var "slot" }
        forM_ [vm, custom] $ \v -> do
          [slot] <- pure v.state.stack
          result <- checkSatWithProps solver (PGT slot (Lit maxSlot) : v.constraints)
          assertBoolM ("expected unsat, got " <> show result) (isQed result)
        forM_ [0, maxSlot] $ \n -> do
          result <- checkSatWithProps solver [PEq SlotNumber (Lit n), PEq Timestamp (Lit 123)]
          case result of
            Cex cex -> liftIO $ do
              Map.lookup SlotNumber cex.blockContext @?= Just n
              subModel cex SlotNumber @?= Right (Lit n)
              replay <- stepSlot (eqReplayVmOpts cex [] "" "")
              replay.state.stack @?= [n]
            _ -> liftIO $ assertFailure ("expected a model, got " <> show result)
  , testCase "RPC and cache distinguish zero, missing and malformed slots" $ do
      let fetch slot = Fetch.fetchQuery Fetch.Latest (const $ pure $ Right $ object $
            [ "miner" .= String "0x12", "timestamp" .= String "0x3", "number" .= String "0x4"
            , "gasLimit" .= String "0x20000", "prevRandao" .= String "0x42" ]
            <> ["slotNumber" .= s | Just s <- [slot]]) Fetch.QueryBlock
      forM_ [(Nothing, Nothing), (Just "0x0", Just 0), (Just "0xffffffffffffffff", Just maxSlot)] $ \(input, expected) -> do
        Right blk <- fetch (String <$> input)
        blk.slotNumber @?= (Lit <$> expected)
        fmap (.slotNumber) (decode (encode blk) :: Maybe RpcBlock) @?= Just blk.slotNumber
      forM_ [String "0x10000000000000000", String "0x", String "-1", String "0xzz", Null, Number 1] $ \bad -> do
        res <- fetch (Just bad)
        assertBool ("invalid slot: " <> show bad) (isLeft res)
  ]

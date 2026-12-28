module EVM.BlobTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT, liftIO)
import Data.Aeson (Value(..), object, (.=), encode, decode)
import Data.Bits (bit)
import Data.Either (isLeft)
import Data.Map.Strict qualified as Map
import Data.Typeable (Typeable)
import Optics.Core ((%), set)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, makeVm, exec1, initialContract)
import EVM.Blob
import EVM.CexReplay (eqReplayVmOpts)
import EVM.Effects (defaultConfig)
import EVM.Exec (run)
import EVM.Expr qualified as Expr
import EVM.Fetch qualified as Fetch
import EVM.Solvers (checkSatWithProps)
import EVM.SymExec.Cex (subModel, subVars)
import EVM.Test.Helpers (hex, test, withDefaultSolver, assertBoolM)
import EVM.Types

tests :: TestTree
tests = testGroup "Blobs"
  [ testCase "EIP-4844 integer series follows the active schedule" $ do
      blobBaseFee amsterdamBlobSchedule 0 @?= Right 1
      blobBaseFee amsterdamBlobSchedule 100000000 @?= Right 5209
  , testCase "EIP-7918 target and strict reserve threshold" $ do
      let excess = calcExcessBlobGas amsterdamBlobSchedule
      excess 0 (13 * gasPerBlob) maxBound @?= Right 0
      excess 0 (14 * gasPerBlob) 16 @?= Right 0
      excess 0 (14 * gasPerBlob) 17 @?= Right (14 * gasPerBlob `div` 3)
      excess (14 * gasPerBlob) gasPerBlob (bit 243) @?= Right (14 * gasPerBlob + 43690)
      excess (15 * gasPerBlob) 0 16 @?= Right gasPerBlob
      excess (15 * gasPerBlob) 0 17 @?= Right (15 * gasPerBlob)
  , testCase "EIP-7918 devnet-4 transition uses the new fraction for the parent" $ do
      -- execution-specs test_reserve_price_at_transition
      let increase = BlobSchedule 21 32 17527006
      calcExcessBlobGas increase 0x125bf5f (19 * gasPerBlob) 0x32 @?= Right 0x132cf5f
      blobBaseFee increase 0x132cf5f @?= Right 3
  , testCase "Reject malformed schedules and arithmetic overflow" $ do
      assertBool "zero fraction" $ isLeft (blobBaseFee (BlobSchedule 6 9 0) 1)
      assertBool "target exceeds max" $ isLeft (calcExcessBlobGas (BlobSchedule 10 9 1) 0 0 0)
      assertBool "gas limit" $ isLeft (calcExcessBlobGas (BlobSchedule 6 maxBound 1) 0 0 0)
      assertBool "excess + used" $ isLeft (calcExcessBlobGas amsterdamBlobSchedule maxBound 1 0)
      assertBool "price" $ isLeft (blobBaseFee amsterdamBlobSchedule maxBound)
  , testCase "BLOBHASH uses the full index and BLOBBASEFEE costs two gas" $ do
      let opts = (defaultVMOpts @Concrete) { gas = 5, txBlobHashes = Just [h0,h1], blobBaseFee = Lit 7 }
      forM_ [(0,h0), (1,h1), (2,0), (bit 64,0), (maxBound,0)] $ \(i, expected) -> do
        vm <- runBlobOps opts i
        vm.state.stack @?= [7,expected]
        vm.state.gas @?= 0
        vm.state.pc @?= 2
      nonBlob <- runBlobOps opts { txBlobHashes = Just [] } 0
      nonBlob.state.stack @?= [7,0]
      forM_ [2,4] $ \gas -> do
        short <- runBlobOps @Concrete opts { gas } 0
        case short.result of
          Just (VMFailure OutOfGas{}) -> pure ()
          r -> assertFailure ("expected out of gas, got " <> show r)
  , testCase "STATICCALL sees the same transaction hashes and block price" $ do
      let runtime = initialContract . RuntimeCode . ConcreteRuntimeCode . hex
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
        { contract = runtime "60405f5f5f61adad5afa5060405ff3"
        , otherContracts = [(LitAddr 0xadad, runtime "5f495f524a60205260405ff3")]
        , txBlobHashes = Just [h0], blobBaseFee = Lit 7 }
      end <- stToIO $ execStateT (run defaultConfig) vm
      case end.result of
        Just (VMSuccess out) -> out @?= ConcreteBuf (word256Bytes h0 <> word256Bytes 7)
        r -> assertFailure ("expected success, got " <> show r)
  , testCase "symbolic index selects only the given hashes" $ do
      let opts = (defaultVMOpts @Symbolic) { txBlobHashes = Just [h0,h1], blobBaseFee = Lit 7 }
          idx = Var "index"
      vm <- runBlobOps opts idx
      forM_ [(0,h0), (1,h1), (2,0), (bit 64,0), (maxBound,0)] $ \(i, expected) ->
        map (Expr.simplify . subVars (Map.singleton idx i)) vm.state.stack @?= [Lit 7,Lit expected]
      nonBlob <- runBlobOps opts { txBlobHashes = Just [] } idx
      nonBlob.state.stack @?= [Lit 7,Lit 0]
  , test "unknown transaction has a bounded contiguous list and a replayable price" $
      withDefaultSolver $ \solver -> do
        let opts = (defaultVMOpts @Symbolic) { txBlobHashes = Nothing, blobBaseFee = BlobBaseFee }
        vm <- liftIO $ runBlobOps opts (Lit 1)
        first <- liftIO $ runBlobOps opts (Lit 0)
        out <- liftIO $ runBlobOps opts (Lit 6)
        liftIO $ out.state.stack @?= [BlobBaseFee,Lit 0]
        [fee,hash1] <- pure vm.state.stack
        [_,hash0] <- pure first.state.stack
        variable <- liftIO $ runBlobOps opts (Var "index")
        [_,hashAtIndex] <- pure variable.state.stack
        forM_ [ [PEq fee (Lit 0)], [PEq hash1 (Lit 7)], [PGT BlobCount (Lit 6)]
              , [PEq hash0 (Lit 0), PEq hash1 (Lit h1)]
              , [PEq (Var "index") (Lit 1), PNeg (PEq hashAtIndex hash1)] ] $ \ps -> do
          res <- checkSatWithProps solver ps
          assertBoolM ("expected unsat, got " <> show res) (isQed res)
        res <- checkSatWithProps solver [PEq hash1 (Lit h1), PEq fee (Lit 7), PEq BlobCount (Lit 2)]
        case res of
          Cex cex -> liftIO $ do
            (Expr.simplify <$> subModel cex hash1) @?= Right (Lit h1)
            replay <- runBlobOps (eqReplayVmOpts cex [] "" "") 1
            replay.state.stack @?= [7,h1]
          _ -> liftIO $ assertFailure ("expected a model, got " <> show res)
  , testCase "RPC derives the blob price, caches it and rejects overflowing excess" $ do
      let fetch excess = Fetch.fetchQuery Fetch.Latest (const $ pure $ Right $ object
            [ "miner" .= String "0x12", "timestamp" .= String "0x3", "number" .= String "0x4"
            , "gasLimit" .= String "0x20000", "prevRandao" .= String "0x42", "excessBlobGas" .= String excess
            ]) Fetch.QueryBlock
      Right blk <- fetch "0x5f5e100"
      blk.blobBaseFee @?= Lit 5209
      fmap (.blobBaseFee) (decode (encode blk) :: Maybe RpcBlock) @?= Just (Lit 5209)
      forM_ ["invalid", "0x10000000000000000", "0xffffffffffffffff"] $ \bad -> do
        res <- fetch bad
        assertBool "invalid excess" (isLeft res)
  ]
  where
    h0 = bit 248 + 42
    h1 = bit 248 + 43

runBlobOps :: (VMOps t, Typeable t) => VMOpts t -> Operand t -> IO (VM t)
runBlobOps opts idx = stToIO $ do
  vm <- makeVm opts { contract = initialContract (RuntimeCode (ConcreteRuntimeCode (hex "494a"))) }
  afterHash <- execStateT (exec1 defaultConfig) (set (#state % #stack) [idx] vm)
  case afterHash.result of
    Nothing -> execStateT (exec1 defaultConfig) afterHash
    Just _ -> pure afterHash

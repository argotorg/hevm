{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-|
Module      : EVM.Test.FuzzSymExec
Description : Differential fuzzing of concrete and symbolic execution against geth's evm

Random programs run in geth's evm and in hevm, concretely and symbolically with
abstract calldata, storage, callvalue and timestamp. The concrete inputs must
select exactly one symbolic leaf, with geth's outcome, and solver models of the
other leaves must reach them in geth. The lockstep properties compare concrete
and symbolic runs after every step.
-}
module EVM.Test.FuzzSymExec (tests, lockstepTests) where

import Control.Monad (forM_, unless, void)
import Control.Monad.IO.Unlift
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as Char8
import Data.IORef (newIORef)
import Data.List (intercalate)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust, fromMaybe)
import Data.Set qualified as Set
import GHC.Clock (getMonotonicTime)
import System.Environment (lookupEnv)
import Test.Tasty (testGroup, after, withResource, TestTree, DependencyType(..))
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck hiding (Failure, Success)
import Witch (into)
import EVM.Concrete qualified as Concrete
import EVM.Format (hexByteString)
import EVM.Solvers
import EVM.Types hiding (Env)
import EVM.Effects
import EVM.Debugger (BranchMode(..))
import EVM.Test.Fuzz.Program
import EVM.Test.Fuzz.Gen
import EVM.Test.Fuzz.Geth qualified as Geth
import EVM.Test.Fuzz.Hevm
import EVM.Test.Fuzz.Case
import EVM.Test.Fuzz.Check
import EVM.Test.Fuzz.Lockstep

fixedCase :: [Item] -> ByteString -> TestCase
fixedCase items cd = TestCase (Prog items []) (Inputs cd mempty 0 1000) 40000 0

pushOps :: [W256] -> [Item]
pushOps = map (\v -> IPush 32 v)

extcodesizeOf :: Expr EAddr -> [Item]
extcodesizeOf addr = pushOps [forceLit (forceEAddrToEWord addr)] <> [IOp OpExtcodesize]

tests :: TestTree
tests = testGroup "contract-quickcheck-run"
    [ testCase "geth-amsterdam-receipt" $ withDir $ \dir -> do
        let items = [IOp OpSlotnum, IPush 0 0, IOp OpSstore, IOp OpStop]
            c = TestCase (Prog items []) (Inputs mempty mempty 1 1000) 200000 0
            -- SLOTNUM, PUSH0 and a cold write to a fresh slot. Header gas
            -- is only the larger dimension; the receipt pays for both.
            execution = 21000 + 2 + 2 + 2100 + 10000
            state = 64 * 1530
            transfer = Geth.GethLog "0xfffffffffffffffffffffffffffffffffffffffe"
              [keccak' "Transfer(address,address,uint256)", into Geth.fromAddress, into contractAddr]
              (ByteStringS (word256Bytes 1))
        g <- Geth.runGeth dir c c.inputs
        g.error @?= Nothing
        g.logs @?= [transfer]
        Map.lookup contractAddr g.storage @?= Just (Map.singleton 0 Geth.slotNumberVal)
        g.gasUsed @?= execution + state
        map (.gas) g.trace @?= [179000, 178998, 178996, 200000 - execution - state]
    , test "amsterdam-modexp-clz-p256verify" $ do
        -- Empty inputs cost the MODEXP minimum and the full P256VERIFY
        -- charge. CLZ(0) supplies P256VERIFY's warm address (0x100).
        let items = pushOps [0, 0, 0, 0, 5, 500] <> [IOp OpStaticcall]
              <> pushOps [0, 0, 0, 0, 0] <> [IOp OpClz] <> pushOps [6900] <> [IOp OpStaticcall]
              <> pushOps [0x100] <> [IOp OpExtcodesize, IOp OpSlotnum, IOp OpStop]
        void $ checkCase 0 (fixedCase items mempty)
    , withResource (newIORef mempty) printCoverage $ \cov ->
      testProperty "random-contract-concrete-call" $ \(c :: TestCase, hashCons :: Bool) ->
      -- the flag is process-wide, so concurrent tests may flip it mid-run; results must not change either way
      discardAfter 20_000_000 $ ioProperty $ runEnv (Env { config = defaultConfig { hashConsExplore = hashCons } }) $ do
        -- to find a case that crashes or runs out of memory
        liftIO $ writeCaseFile "random-contract-concrete-call" $ show c
          <> "\nmain: " <> bsToHex (assembleItems c.prog.main) <> "\ncallee: " <> bsToHex (assembleItems c.prog.callee)
        t0 <- liftIO getMonotonicTime
        report <- checkCase 3 c
        t1 <- liftIO getMonotonicTime
        liftIO $ addCoverage cov report
        let secs = t1 - t0
            time | secs < 1 = "<1s" | secs < 5 = "1-5s" | secs < 20 = "5-20s" | otherwise = ">20s"
            tables = Map.fromListWith (flip (<>)) [(t, [l]) | (t, l) <- ("case time", time) : report.tables]
        pure $ foldr (uncurry tabulate) (property True) (Map.toList tables)
      -- runs only the symbolic phase on the bytecode in HEVM_FUZZ_MAIN and HEVM_FUZZ_CALLEE, to minimize crashes
      , test "symbolic-from-env" $ liftIO (lookupEnv "HEVM_FUZZ_MAIN") >>= mapM_ (\m -> do
          cl <- fromMaybe "" <$> liftIO (lookupEnv "HEVM_FUZZ_CALLEE")
          let hex = fromJust . hexByteString . Char8.pack
              c = TestCase (Prog [IRaw (hex m)] [IRaw (hex cl)]) (Inputs mempty mempty 0 1) 300000 1
          r <- withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> runSymbolic solvers c
          liftIO $ putStrLn $ "symbolic leaves: " <> show (length . (.leaves) <$> r))
      , after AllFinish "random-contract-concrete-call" $ test "symbolic-jump-calldata-length" $ do
        _ <- checkCase 0 (fixedCase [IOp OpCalldatasize, IOp OpJump] (BS.replicate 5 0))
        pure ()
      , after AllFinish "random-contract-concrete-call" $ test "calldata-wraparound-1" $ do
        let items = concat
              [ pushOps [0xff, 31] <> [IOp OpMstore8] -- value, offs
              , pushOps [0x3, maxBound, 0x0] <> [IOp OpCalldatacopy] -- size, offs, destOffs
              , pushOps [0x20, 0] <> [IOp OpReturn] -- datasize, offs
              ]
        _ <- checkCase 0 (fixedCase items (BS.pack [1, 2, 3, 4, 5]))
        pure ()
      , after AllFinish "calldata-wraparound-1" $ test "calldata-wraparound-2" $ do
        let items = concat
              [ pushOps [0xff, 0] <> [IOp OpMstore8]
              , pushOps [0x10, maxBound, 0x0] <> [IOp OpCalldatacopy]
              , pushOps [0x20, 0] <> [IOp OpReturn]
              ]
        _ <- checkCase 0 (fixedCase items (BS.pack [1, 2, 3, 4, 5]))
        pure ()
      , after AllFinish "calldata-wraparound-2" $ test "codecopy-symbolic-offset-wraparound" $ do
        let items = concat
              [ pushOps [4] <> [IOp OpCallvalue, IOp OpNot] <> pushOps [6] <> [IOp OpCodecopy] -- size, ~callvalue, destOffs
              , pushOps [0x60, 0] <> [IOp OpReturn]
              ]
        _ <- checkCase 0 (fixedCase items mempty)
        pure ()
      , after AllFinish "codecopy-symbolic-offset-wraparound" $ test "calldata-overwrite-with-0-if-oversized" $ do
        -- supposed to copy 1...6 and then 0s, overwriting the 0xff with 0
        let items = concat
              [ pushOps [0xff, 1] <> [IOp OpMstore8]
              , pushOps [10, 0, 0] <> [IOp OpCalldatacopy]
              , pushOps [10, 0] <> [IOp OpReturn]
              ]
        _ <- checkCase 0 (fixedCase items (BS.pack [1, 2, 3, 4, 5, 6]))
        pure ()
      , after AllFinish "calldata-overwrite-with-0-if-oversized" $ test "calldata-overwrite-correct-size" $ do
        let items = concat
              [ pushOps [0xff, 8] <> [IOp OpMstore8]
              , pushOps [10, 0, 0] <> [IOp OpCalldatacopy]
              , pushOps [10, 0] <> [IOp OpReturn]
              ]
        _ <- checkCase 0 (fixedCase items (BS.pack [1, 2, 3, 4, 5, 6]))
        pure ()
      , after AllFinish "calldata-overwrite-correct-size" $ test "reverted-call-drops-logs" $ do
        let callee = pushOps [0, 0] <> [IOp (OpLog 0)] <> pushOps [0, 0] <> [IOp OpRevert]
            items = pushOps [0, 0, 0, 0, 0, into calleeAddr, 0xffffff] <> [IOp OpCall]
              <> pushOps [0, 0] <> [IOp OpReturn]
        _ <- checkCase 0 (fixedCase items mempty) { prog = Prog items callee }
        pure ()
      , after AllFinish "reverted-call-drops-logs" $ test "precompile-copies-only-its-output" $ do
        -- ripemd160 returns 32 bytes, so the second word of the return buffer is kept
        let items = pushOps [maxBound, 0x20] <> [IOp OpMstore]
              <> pushOps [0x40, 0, 0x20, 0, 0, 3, 0xffffff] <> [IOp OpCall]
              <> pushOps [0x40, 0] <> [IOp OpReturn]
        _ <- checkCase 0 (fixedCase items mempty)
        pure ()
      , after AllFinish "precompile-copies-only-its-output" $ test "call-stipend-requires-upfront-gas" $ do
        let items = pushOps [0, 0, 0, 0, 1, 4, 0] <> [IOp OpCall, IOp OpStop]
            -- Zero-value transaction, seven pushes, warm access, account
            -- write plus stipend, and a new leaf at the empty precompile.
            required = 15000 + 7 * 3 + 100 + 9000 + 2300 + 120 * 1530
        forM_ [required - 1, required] $ \gasLimit -> do
          report <- checkCase 0 (fixedCase items mempty) { gasLimit }
          liftIO $ Set.member "STOP" report.executed @?= (gasLimit == required)
      , after AllFinish "call-stipend-requires-upfront-gas" $ test "failed-precompile-clears-returndata" $ do
        let callee = pushOps [0x40, 0] <> [IOp OpRevert]
            items = pushOps [0, 0, 0, 0, 0, into calleeAddr, 0xffffff] <> [IOp OpCall]
              -- ecPairing fails on input that is not a multiple of 192 bytes
              <> pushOps [0, 0, 0x80, 0, 0, 8, 0xffffff] <> [IOp OpCall]
              <> [IOp OpReturndatasize] <> pushOps [0] <> [IOp OpMstore]
              <> pushOps [0x20, 0] <> [IOp OpReturn]
        _ <- checkCase 0 (fixedCase items mempty) { prog = Prog items callee }
        pure ()
      , after AllFinish "failed-precompile-clears-returndata" $ test "msize-after-symbolic-access" $ do
        -- the LOG0 expands memory at an offset from calldata
        let items = pushOps [1, 4] <> [IOp OpCalldataload, IOp (OpLog 0), IOp OpMsize]
              <> pushOps [0] <> [IOp OpMstore] <> pushOps [0x20, 0] <> [IOp OpReturn]
        _ <- checkCase 0 (fixedCase items (BS.replicate 36 0))
        pure ()
      , after AllFinish "msize-after-symbolic-access" $ test "calldata-offset-copy" $ do
        let items = concat
              [ pushOps [0xff, 8] <> [IOp OpMstore8]
              , pushOps [0xff, 1] <> [IOp OpMstore8]
              , pushOps [10, 4, 0] <> [IOp OpCalldatacopy]
              , pushOps [10, 0] <> [IOp OpReturn]
              ]
        _ <- checkCase 0 (fixedCase items (BS.pack [1, 2, 3, 4, 5, 6]))
        pure ()
      , after AllFinish "calldata-offset-copy" $ test "create-balance-before-collision" $ do
        -- Both destinations are occupied. The unfunded attempt leaves the address
        -- cold and the nonce unchanged, so the funded CREATE still collides.
        let first = Concrete.createAddress contractAddr 0x48
            check op salt dest = do
              let items = pushOps (salt <> [1, 0, contractBalance + 1]) <> [IOp op] <> extcodesizeOf dest
                       <> pushOps [0, 0, contractBalance] <> [IOp OpCreate] <> extcodesizeOf first <> [IOp OpStop]
              void $ checkCase 0 (fixedCase items mempty) { gasLimit = 100000 }
        check OpCreate [] first
        check OpCreate2 [1] (Concrete.create2Address contractAddr 1 createInitCode)
      , after AllFinish "create-balance-before-collision" $ test "create2-warm-after-revert" $ do
        let initCode = BS.pack [0x5f, 0x5f, 0xfd] -- PUSH0 PUSH0 REVERT
            dest = Concrete.create2Address contractAddr 0 initCode
            items = pushOps [word initCode, 0] <> [IOp OpMstore]
                 <> pushOps [0, 3, 29, 0] <> [IOp OpCreate2] <> extcodesizeOf dest <> [IOp OpStop]
        -- Fund the new account up front even though REVERT refills it.
        report <- checkCase 0 (fixedCase items mempty) { gasLimit = 100000 + 120 * 1530 }
        liftIO $ Set.member "REVERT" report.executed @?= True
        liftIO $ Set.member "EXTCODESIZE" report.executed @?= True
    ]


lockstepTests :: TestTree
lockstepTests = testGroup "lockstep-fuzz"
  [ -- the case from HEVM_FUZZ_* with HEVM_FUZZ_PICKS and HEVM_FUZZ_MODE, that model-guided-lockstep prints
    test "model-guided-from-env" $ liftIO caseFromEnv >>= mapM_ (\c -> do
      picks <- liftIO $ maybe [] (map read . splitOn' ',') <$> lookupEnv "HEVM_FUZZ_PICKS"
      mode <- liftIO $ maybe SolverBranches modeOf <$> lookupEnv "HEVM_FUZZ_MODE"
      -- failures are raised; what is returned only labels the case
      void $ withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> modelGuided solvers mode c picks)
  , testProperty "model-guided-lockstep" $ \(c :: TestCase) -> forAll (vectorOf 50 (chooseInt (0, 7))) $ \picks ->
      forAll (elements [SolverBranches, ExplorerBranches, CheckedBranches]) $ \mode ->
      within 300_000_000 $ ioProperty $ runEnv testEnv $ withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> do
        liftIO $ writeCaseFile "model-guided-lockstep" $ show c <> "\nreproduce with: " <> reproduction c c.inputs
          <> " HEVM_FUZZ_PICKS=" <> intercalate "," (map show picks) <> " HEVM_FUZZ_MODE=" <> show mode
        modelGuided solvers mode c picks
  , testProperty "debugger-vs-geth" $ \(c :: TestCase) -> forAll (resize 25 (listOf genMove)) $ \moves -> forAll genSnapEvery $ \every ->
      within 300_000_000 $ ioProperty $ do
        writeCaseFile "debugger-vs-geth" $ show c <> "\nmoves: " <> show moves <> "\nreproduce with: " <> reproduction c c.inputs
        r <- debuggerVsGeth every c moves
        pure $ tabulate "steps compared with geth" [bucket r.steps]
             $ tabulate "states revisited and compared" [bucket r.revisits]
             $ tabulate "moves that went back" [bucket r.wentBack]
             $ tabulate "of them, back past a snapshot" [bucket r.acrossSnapshots]
             $ tabulate "outcome" [r.outcome]
             $ tabulate "max call depth" [show r.depth]
             $ tabulate "opcodes run, in cases" (Set.toList r.ops) True
  , test "extcodehash-after-symbolic-transfer" $ withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> do
      -- a value that may be 0 makes the precompile's balance symbolic
      let c = TestCase (Prog
            [ IPush 0 0, IPush 0 0, IPush 0 0, IPush 0 0, IPush 0 0, IOp OpCalldataload, IPush 1 4, IPush 3 0xffffff
            , IOp OpCall, IOp OpPop, IPush 1 4, IOp OpExtcodehash, IPush 0 0, IOp OpMstore, IPush 1 0x20, IPush 0 0, IOp OpReturn ] [])
            (Inputs "" mempty 0 0x10000000000) 931794 0x12c
      forM_ [SolverBranches, ExplorerBranches, CheckedBranches] $ \mode ->
        lockstepCase solvers mode c >>= \case
          Left err -> liftIO $ failWith c c.inputs (show mode <> ": " <> err)
          Right r -> liftIO $ unless (r.stopped == "halted") $ assertFailure ("stopped: " <> r.stopped)
  , test "lockstep-speculative-return-preserves-caller-memory" $ withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> do
      -- The actual call reverts. A speculative RETURN must neither overwrite the
      -- second word with zeros nor run the caller's MSTORE at offset 1.
      let caller = pushOps [1, 32] <> [IOp OpMstore]
                <> pushOps [0x40, 32, 32, 0, 0, 0, into calleeAddr, 0xffffff] <> [IOp OpCall, IOp OpMstore]
          callee = [IOp OpTimestamp, IPush 1 32, IOp OpMstore, IOp OpTimestamp, IJump True 0]
                <> pushOps [32, 0] <> [IOp OpReturn, ILabel 0] <> pushOps [0, 0] <> [IOp OpRevert]
          c = (fixedCase caller mempty) { prog = Prog caller callee }
      lockstepCase solvers SolverBranches c >>= \case
        Left err -> liftIO $ failWith c c.inputs err
        Right r -> liftIO $ unless (r.stopped == "halted") $ assertFailure ("stopped: " <> r.stopped)
  , -- RETURN with a single, symbolic item: splitting its offset forked before the underrun,
    -- so the symbolic run went on where the concrete one halted
    test "lockstep-return-underrun" $ do
      let hex = fromJust . hexByteString . Char8.pack
          c = TestCase (Prog [IRaw (hex "600969000000000000000000321261002b575b6002600314610030576400000000605b6040600361003a575b61002b575b5b61003157610054575b143463c0de00025c6001018063c0de00025d60031161003a575b5b5b5b5b61005857610061565bf3")] [IRaw (hex "610005565b5b")])
                (Inputs mempty mempty 0 0xa6f54bae64) 804860 1
      withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> forM_ [SolverBranches, ExplorerBranches, CheckedBranches] $ \mode ->
        lockstepCase solvers mode c >>= \case
          Left err -> liftIO $ failWith c c.inputs (show mode <> ": " <> err)
          Right r -> liftIO $ unless (r.stopped == "halted") $ assertFailure ("stopped: " <> r.stopped)
  , -- RETURN at an offset with two values: splitting it forked instead of halting
    test "lockstep-return-small-offset" $ do
      let hex = fromJust . hexByteString . Char8.pack
          c = TestCase (Prog [IRaw (hex "6060602435600116f35b5b5b61000b575b610027575b5b610016575b610020575b5b610021575b5b5b5b610045575b5b61002f57610038575b5b61003f565b5b61003f575b5b5b5b")] [IRaw (hex "5b5b5b")])
                (Inputs mempty mempty 0 0xda14568fee) 130206 0x100
      withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> forM_ [SolverBranches, ExplorerBranches, CheckedBranches] $ \mode ->
        lockstepCase solvers mode c >>= \case
          Left err -> liftIO $ failWith c c.inputs (show mode <> ": " <> err)
          Right r -> liftIO $ unless (r.stopped == "halted") $ assertFailure ("stopped: " <> r.stopped)
  , -- EXTCODEHASH of a precompile after a CALL that sends it x & 0: its balance is a
    -- term equal to 0, so the account is empty and the hash is 0
    test "lockstep-extcodehash-zero-transfer" $ do
      let hex = fromJust . hexByteString . Char8.pack
          c = TestCase (Prog [IRaw (hex "600a60247d00000000000000000000000000000000000000000000000000000000004060206024355f16600462fffffff15b5b5b5b5b6b0000000000000000000000043f5b610044575b5b")] [IRaw (hex "5b5b5b")])
                (Inputs mempty mempty 0x227 0xb9bf20812) 348747 0x100
      withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> forM_ [SolverBranches, ExplorerBranches, CheckedBranches] $ \mode ->
        lockstepCase solvers mode c >>= \case
          Left err -> liftIO $ failWith c c.inputs (show mode <> ": " <> err)
          Right r -> liftIO $ unless (r.stopped == "halted") $ assertFailure ("stopped: " <> r.stopped)
  , -- the case from the HEVM_FUZZ_* variables that a failure prints, in every branch mode
    test "lockstep-from-env" $ liftIO caseFromEnv >>= mapM_ (\c ->
      withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> forM_ [SolverBranches, ExplorerBranches, CheckedBranches] $ \mode ->
        lockstepCase solvers mode c >>= \case
          Left err -> liftIO $ failWith c c.inputs (show mode <> ": " <> err)
          Right r -> liftIO $ putStrLn $ show mode <> ": " <> r.stopped <> " after " <> show r.steps <> " steps, "
                       <> show r.compared <> " values compared")
  , testProperty "symbolic-lockstep" $ \(c :: TestCase) -> forAll (elements [SolverBranches, ExplorerBranches, CheckedBranches]) $ \mode ->
      within 300_000_000 $ ioProperty $ runEnv testEnv $ withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> do
        -- to find a case that crashes, hangs or runs out of memory
        liftIO $ writeCaseFile "symbolic-lockstep" $ show c <> "\nmode: " <> show mode
          <> "\nreproduce with: " <> reproduction c c.inputs
        lockstepCase solvers mode c >>= \case
          Left err -> liftIO $ failWith c c.inputs err
          Right r -> pure $ tabulate "stopped" [r.stopped]
                          $ tabulate "opcodes compared after, in cases" (Set.toList r.ops)
                          $ tabulate "branch mode" [show mode]
                          $ tabulate "decided by simplification" [bucket r.static]
                          $ tabulate "steps" [bucket r.steps]
                          $ tabulate "branches taken" [bucket r.branches]
                          $ tabulate "sides retried" [bucket r.retries]
                          $ tabulate "values compared" [bucket r.compared]
                          $ tabulate "stack words left symbolic" [bucket r.opaque]
                          $ tabulate "deferred comparisons (merged jumps)" [bucket r.deferredChecked] (property True)
  ]

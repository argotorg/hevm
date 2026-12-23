{-|
Module      : EVM.Test.FoundryTests
Description : hevm test on the Solidity files in test/contracts

Each case compiles a file with forge and checks whether hevm reports
counterexamples or warnings.
-}
module EVM.Test.FoundryTests (tests) where

import Control.Monad (forM_)
import Control.Monad.Catch (MonadMask)
import Control.Monad.IO.Class
import Control.Monad.Reader (ReaderT)
import Data.ByteString qualified as BS
import Data.Foldable (toList)
import Data.Map qualified as Map
import Data.Text (Text, count, isPrefixOf, unpack)
import System.Directory (createDirectory)
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process (callProcess)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.ABI (Sig(..))
import EVM.Dapp (TestMethodFilter, TestMethodInfo(..))
import EVM.Effects
import EVM.Fetch qualified as Fetch
import EVM.Solidity (BuildOutput(..), Contracts(..), ProjectType(..), SolcContract(..), SourceCache(..), SrcMap(..), readBuildOutput)
import EVM.Test.Utils (WithOutput, assertRun, runForgeTest, runForgeTestResults, runForgeTestResultsCustom, runForgeTestResultsWith)
import EVM.Types (regexMatches)
import EVM.UnitTest (UnitTestOptions(allowInternalExpectRevert))

foundryTestConfig :: Config
foundryTestConfig = defaultConfig


test :: TestName -> ReaderT Env IO () -> TestTree
test a b = testCase a $ runEnv (Env foundryTestConfig) b

testAbstractArith :: TestName -> ReaderT Env IO () -> TestTree
testAbstractArith a b =
  testCase a $ runEnv (Env (foundryTestConfig { abstractArith = True })) b

tests :: TestTree
tests = testGroup "Foundry tests"
    [ test "incremental-build-source-ids" $ withSystemTempDirectory "srcids" $ \root -> do
        -- each build numbers its sources from 0, so A.sol and B.sol both get id 0
        liftIO $ do
          createDirectory (root </> "src")
          writeFile (root </> "foundry.toml") "[profile.default]\nast = true\n"
          writeFile (root </> "src" </> "A.sol") "contract A { function f(uint x) public pure returns (uint) { require(x > 1); return x - 1; } }\n"
          callProcess "forge" ["build", "--root", root]
          writeFile (root </> "src" </> "B.sol") "contract B { function g(uint x) public pure returns (uint) { require(x > 2); return x - 2; } }\n"
          callProcess "forge" ["build", "--root", root]
        Right out <- readBuildOutput root Foundry
        let Contracts cs = out.contracts
        forM_ [("src/A.sol:A", "src/A.sol"), ("src/B.sol:B", "src/B.sol")] $ \(name, file) -> liftIO $ do
          c <- maybe (assertFailure $ "missing " <> unpack name) pure (Map.lookup name cs)
          let resolved = [fp | sm <- toList c.runtimeSrcmap, Just (fp, _) <- [Map.lookup sm.file out.sources.files]]
          assertBool "the source map resolves" (not (null resolved))
          assertBool ("all of " <> unpack name <> " maps to " <> file) (all (== file) resolved)
    , test "crlf-source-map" $ withSystemTempDirectory "crlf" $ \root -> do
        liftIO $ do
          createDirectory (root </> "src")
          writeFile (root </> "foundry.toml") "[profile.default]\nast = true\n"
          BS.writeFile (root </> "src" </> "A.sol") $
            "contract A {\r\n function f(uint x) external pure returns(uint) {\r\n return x + 12345;\r\n }\r\n}\r\n"
          callProcess "forge" ["build", "--root", root]
        Right out <- readBuildOutput root Foundry
        let Contracts cs = out.contracts
            snippets = [BS.take sm.length (BS.drop sm.offset bytes)
                       | Just c <- [Map.lookup "src/A.sol:A" cs], sm <- toList c.runtimeSrcmap
                       , Just (_, bytes) <- [Map.lookup sm.file out.sources.files]]
        liftIO $ assertBool ("source map excerpts: " <> show snippets) ("x + 12345" `elem` snippets)
    , test "Trivial-Pass" $ do
        let testFile = "test/contracts/pass/trivial.sol"
        executeSingleMethod testFile "prove_true" >>= assertRun "test result" (True, True)
    , test "symbolic caller in constructor and setUp" $ do
        let file = "test/contracts/fail/symbolicSetupCaller.sol"
        (methods, output) <- runForgeTestResultsWith id file
          (\(TestMethodInfo _ (Sig name _)) -> "prove_" `isPrefixOf` name) Nothing Nothing False Fetch.noRpc
        let expected = Map.fromList
              [ ("prove_context", (True, True))
              , ("prove_neverOne", (False, True))
              , ("prove_neverTwo", (False, True))
              , ("prove_survivingBranch", (True, True))
              , ("setUp", (True, False)) ]
        assertRun "both outcomes of setUp must reach the proofs" expected
          (Map.fromList [(name, result) | ((_, name), result) <- methods], output)
        liftIO $ assertEqual (unpack output) 2 (count "[validated]" output)
    , test "arbitrary storage and random words" $ do
        (methods, output) <- runForgeTestResultsWith id "test/contracts/fail/symbolicCheatInputs.sol"
          (\(TestMethodInfo _ (Sig name _)) -> "prove_" `isPrefixOf` name || name == "invariant_prefixReplay") Nothing Nothing False Fetch.noRpc
        let expected = Map.fromList [(name, (passes, True)) | (name, passes) <-
              [("invariant_prefixReplay", False), ("prove_setupReplay", False), ("prove_fresh", False), ("prove_slotReplay", False),
               ("prove_bounds", True), ("prove_writeAndRepeat", True)]]
        assertRun "cheatcode properties" expected (Map.fromList [(n, r) | ((_, n), r) <- methods], output)
        liftIO $ assertEqual (unpack output) 4 (count "[validated]" output)
    , test "bounded setup loop" $ do
        let run limit = runForgeTestResultsWith id "test/contracts/pass/boundedSetup.sol"
              (\(TestMethodInfo _ (Sig name _)) -> name == "prove_sum") Nothing (Just limit) False Fetch.noRpc
            proof = (("BoundedSetup", "prove_sum"), (True, True))
        run 2 >>= assertRun "another iteration is infeasible" [proof]
        run 1 >>= assertRun "another iteration is feasible" [(("BoundedSetup", "setUp"), (True, False)), proof]
    , test "Foundry" $ do
        -- quick smokecheck to make sure that we can parse ForgeStdLib style build outputs
        -- return is a pair of (No Cex, No Warnings)
        let cases =
              [ ("test/contracts/pass/trivial.sol",       ".*", (True, True))
              , ("test/contracts/pass/dsProvePass.sol",   ".*", (True, True))
              , ("test/contracts/pass/revertEmpty.sol",   ".*", (True, True))
              , ("test/contracts/pass/revertString.sol",  ".*", (True, True))
              , ("test/contracts/pass/requireEmpty.sol",  ".*", (True, True))
              , ("test/contracts/pass/requireString.sol", ".*", (True, True))
              -- overapproximation
              , ("test/contracts/pass/no-overapprox-staticcall.sol", ".*", (True, True))
              , ("test/contracts/pass/no-overapprox-delegatecall.sol", ".*", (True, True))
              -- failure cases
              , ("test/contracts/fail/trivial.sol",       ".*", (False, False))
              , ("test/contracts/fail/dsProveFail.sol",   "prove_add", (False, True))
              , ("test/contracts/fail/dsProveFail.sol",   "prove_multi", (False, True))
              -- all branches revert, which is a warning
              , ("test/contracts/fail/dsProveFail.sol",   "prove_trivial.*", (False, False))
              , ("test/contracts/fail/dsProveFail.sol",   "prove_distributivity", (False, True))
              , ("test/contracts/fail/assertEq.sol",      ".*", (False, True))
              -- bad cheatcode detected, hence the warning
              , ("test/contracts/fail/bad-cheatcode.sol", ".*", (False, False))
              , ("test/contracts/fail/failCall.sol",      ".*", (False, True))
              , ("test/contracts/fail/selectForkMissing.sol", ".*", (False, True))
              -- cheatcodes that cannot handle their symbolic arguments must leave the path partial
              , ("test/contracts/fail/symbolicCheatArgs.sol", ".*", (True, False))
              -- symbolic failures -- either the text or the selector is symbolic
              , ("test/contracts/fail/symbolicFail.sol",      "prove_conc_fail_allrev.*", (False, False))
              , ("test/contracts/fail/symbolicFail.sol",      "prove_conc_fail_somerev.*", (False, True))
              , ("test/contracts/fail/symbolicFail.sol",      "prove_symb_fail_allrev_text.*", (False, False))
              , ("test/contracts/fail/symbolicFail.sol",      "prove_symb_fail_somerev_text.*", (False, True))
              , ("test/contracts/fail/symbolicFail.sol",      "prove_symb_fail_allrev_selector.*", (False, False))
              , ("test/contracts/fail/symbolicFail.sol",      "prove_symb_fail_somerev_selector.*", (False, True))
              -- vm.etch
              , ("test/contracts/pass/etch.sol",          "prove_etch.*", (True, True))
              , ("test/contracts/pass/etch.sol",          "prove_deal.*", (True, True))
              , ("test/contracts/fail/etchFail.sol",      "prove_etch_fail.*", (False, True))
              ]
        forM_ cases $ \(testFile, match, expected) -> do
          assertAllTestMethodsMatching testFile match expected
    , test "Trivial-Fail" $ do
        let testFile = "test/contracts/fail/trivial.sol"
        executeSingleMethod testFile "prove_false" >>= assertRun "test result" (False, False)
    , test "Abstract" $ do
        let testFile = "test/contracts/pass/abstract.sol"
        assertAllMethodsWithPrefix testFile "test" (True, True)
    , test "Constantinople" $ do
        let testFile = "test/contracts/pass/constantinople.sol"
        assertAllMethodsWithPrefix testFile "check_" (True, True)
    , test "Fusaka" $ do
        let testFile = "test/contracts/pass/fusaka.sol"
        assertAllMethodsWithPrefix testFile "check_" (True, True)
    , test "Prove-Tests-Pass" $ do
        let testFile = "test/contracts/pass/dsProvePass.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "prefix-check" $ do
        let testFile = "test/contracts/fail/check-prefix.sol"
        executeSingleMethod testFile "check_trivial" >>= assertRun "test result" (False, False)
    , test "transfer-dapp" $ do
        let testFile = "test/contracts/pass/transfer.sol"
        executeSingleMethod testFile "prove_transfer" >>= assertRun "should prove transfer" (True, True)
    , test "nonce-issues" $ do
        let testFile = "test/contracts/pass/nonce-issues.sol"
        executeSingleMethod testFile "prove_prank_addr_exists" >>= assertRun "should not bail" (True, True)
        executeSingleMethod testFile "prove_nonce_addr_nonexistent" >>= assertRun "should not bail" (True, True)
    , test "Prove-Tests-Fail" $ do
        let testFile = "test/contracts/fail/dsProveFail.sol"
        executeSingleMethod testFile "prove_trivial" >>= assertRun "prove_trivial" (False, False)
        executeSingleMethod testFile "prove_trivial_dstest" >>= assertRun "prove_trivial_dstest" (False, False)
        executeSingleMethod testFile "prove_add" >>= assertRun "prove_add" (False, True)
        runForgeTestResultsCustom testFile (\(TestMethodInfo _ (Sig name _)) -> name == "prove_smtTimeout") (Just 1) Nothing False Fetch.noRpc
          >>= assertRun "prove_smtTimeout" [(True, False)]
        executeSingleMethod testFile "prove_multi" >>= assertRun "prove_multi" (False, True)
        executeSingleMethod testFile "prove_distributivity" >>= assertRun "prove_distributivity" (False, True)
    , test "Loop-Tests" $ do
        let testFile = "test/contracts/pass/loops.sol"
        runForgeTestResultsCustom testFile (\(TestMethodInfo _ (Sig name _)) -> name == "prove_loop") Nothing (Just 10) False Fetch.noRpc
          >>= assertRun "test result" [(True, False)]
        runForgeTestResultsCustom testFile (\(TestMethodInfo _ (Sig name _)) -> name == "prove_loop") Nothing (Just 100) False Fetch.noRpc
          >>= assertRun "test result" [(False, False)]
    , test "Repeated-Calls-Not-Loop" $ do
        let testFile = "test/contracts/pass/repeated-calls.sol"
        executeSingleMethod testFile "prove_seven_calls" >>= assertRun "test result" (True, True)
    , test "Cheat-Codes-Pass" $ do
        let testFile = "test/contracts/pass/cheatCodes.sol"
        executeAllMethodsWithPrefix testFile "prove" >>= assertRun "test result" (True, False)
    , test "Expect-Revert-Pass" $ do
        let testFile = "test/contracts/pass/expectRevert.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "Expect-Revert-Fail" $ do
        let testFile = "test/contracts/fail/expectRevert.sol"
        assertAllMethodsWithPrefix testFile "prove" (False, True)
    , test "Expect-Revert-Internal" $ do
        (methods, output) <- runForgeTestResultsWith (\opts -> opts { allowInternalExpectRevert = True })
          "test/contracts/fail/internalExpectRevert.sol" (\(TestMethodInfo _ (Sig name _)) -> "prove_" `isPrefixOf` name)
          Nothing Nothing False Fetch.noRpc
        let expected = Map.fromList
              [ ("prove_match", (True, True)), ("prove_rollback", (True, True))
              , ("prove_mismatch", (False, True))
              -- These unconditional failures also warn that all branches reverted.
              , ("prove_missing", (False, False)), ("prove_wrongReverter", (False, False))
              , ("prove_resume", (False, False)) ]
        assertRun "same-frame reverts" expected (Map.fromList [(name, r) | ((_, name), r) <- methods], output)
        liftIO $ assertEqual (unpack output) 4 (count "[validated]" output)
        liftIO $ assertEqual (unpack output) 1 (count "prove_mismatch(42)" output)
    , test "Precompile-Cheats-Fail" $ do
        let testFile = "test/contracts/fail/precompileCheats.sol"
        executeSingleMethod testFile "prove_prank_not_kept_past_precompile" >>= assertRun "prank must be used up by the precompile call" (False, False)
        executeSingleMethod testFile "prove_expectRevert_on_succeeding_precompile" >>= assertRun "a succeeding precompile call must fail expectRevert" (False, False)
    -- the replay used to crash and then hang
    , localOption (mkTimeout 120_000_000) $ test "Tx-Context-Cex" $ do
        let testFile = "test/contracts/fail/txContextCex.sol"
        executeSingleMethod testFile "prove_origin" >>= assertRun "origin cex" (False, True)
        executeSingleMethod testFile "prove_coinbase" >>= assertRun "coinbase cex" (False, True)
    , test "Unlinked-Library-Skipped" $ do
        let testFile = "test/contracts/pass/unlinkedLibrary.sol"
        executeSingleMethod testFile "prove_unrelated" >>= assertRun "a non-test contract with unlinked libraries must not stop the tests" (True, True)
    , test "Cheat-Codes-Fork-Pass" $ do
        let testFile = "test/contracts/pass/cheatCodesFork.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "Unwind" $ do
        let testFile = "test/contracts/pass/unwind.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "Keccak" $ do
        let testFile = "test/contracts/pass/keccak.sol"
        executeSingleMethod testFile "prove_access" >>= assertRun "test result" (True, True)
    , test "Symbolic-Key-SLoad" $ do
        -- #1082: without the fix the untouched-mapping read does not complete
        let testFile = "test/contracts/pass/symbolicKeySload.sol"
        executeSingleMethod testFile "prove_symbolic_key_empty_store" >>= assertRun "empty store reads zero" (True, True)
        executeSingleMethod testFile "prove_symbolic_key_untouched_mapping" >>= assertRun "untouched mapping reads zero" (True, True)
    , test "Symbolic-Key-SLoad-Fail" $ do
        -- #1082 soundness: same-mapping entries must be kept, so this falsifies
        let testFile = "test/contracts/fail/symbolicKeySload.sol"
        executeSingleMethod testFile "prove_same_mapping_falsifiable" >>= assertRun "same-mapping read must falsify" (False, True)
    , testAbstractArith "Abstract-Arithmetic-Storage-Reads" $ do
        let testFile = "test/contracts/pass/abstractArithStorage.sol"
        runForgeTestResultsCustom testFile
          (\(TestMethodInfo _ (Sig name _)) -> name == "check_constCancelConcreteKey")
          (Just 10) Nothing False Fetch.noRpc
          >>= assertRun "test result" [(True, True)]
    , test "Mapping-Decomposition" $ do
        let testFile = "test/contracts/pass/mappingDecomposition.sol"
        executeSingleMethod testFile "prove_unwritten" >>= assertRun "unwritten mapping reads zero" (True, True)
    , test "Mapping-Decomposition-Fail" $ do
        let testFile = "test/contracts/fail/mappingDecomposition.sol"
        executeSingleMethod testFile "prove_written_is_zero" >>= assertRun "written mapping read must falsify" (False, True)
    , test "Packed-Storage-Fields" $ do
        let testFile = "test/contracts/pass/packedStorageFields.sol"
        executeSingleMethod testFile "prove_read_back" >>= assertRun "packed fields retain their values" (True, True)
    , test "Array-Mapping-Same-Slot" $ do
        let testFile = "test/contracts/pass/arrayMappingSameSlot.sol"
        executeSingleMethod testFile "prove_array_write_not_read" >>= assertRun "array write is not a mapping write" (True, True)
    , test "Array-Mapping-Same-Slot-Fail" $ do
        let testFile = "test/contracts/fail/arrayMappingSameSlot.sol"
        executeSingleMethod testFile "prove_array_write_read" >>= assertRun "unwritten mapping read must falsify" (False, True)
    , test "Array-Bounded-Index" $ do
        let testFile = "test/contracts/pass/arrayBoundedIndex.sol"
        executeSingleMethod testFile "prove_owner_unchanged" >>= assertRun "an in-bounds array write cannot reach slot 0" (True, True)
    , testCase "Array-Long-Keccak-Distance" $ do
        let testFile = "test/contracts/pass/arrayLong.sol"
            run distance = runEnv (Env foundryTestConfig { keccakDistance = distance }) $ executeSingleMethod testFile "prove_mapping_unchanged"
        run 256 >>= assertBool "keccaks 256 apart let the array reach the mapping" . not . fst . fst
        run 1024 >>= assertEqual "keccaks 1024 apart do not" (True, True) . fst
    , test "Array-Unbounded-Index-Fail" $ do
        let testFile = "test/contracts/fail/arrayUnboundedIndex.sol"
        run@(_, output) <- executeSingleMethod testFile "prove_owner_unchanged"
        assertRun "an unbounded array write can reach slot 0" (False, True) run
        liftIO $ assertEqual (unpack output) 1 (count "[validated]" output)
    , test "Keccak-Literal-Slot" $ do
        let testFile = "test/contracts/pass/keccakLiteralSlot.sol"
        executeSingleMethod testFile "prove_other_mapping" >>= assertRun "folded slot literal must not alias another mapping" (True, True)
    , test "Keccak-Literal-Slot-Fail" $ do
        let testFile = "test/contracts/fail/keccakLiteralSlot.sol"
        executeSingleMethod testFile "prove_same_mapping" >>= assertRun "folded slot literal of the same mapping must falsify" (False, True)
    , test "Recorded-Preimage-Loop" $ do
        let testFile = "test/contracts/pass/recordedPreimageLoop.sol"
        runForgeTestResultsCustom testFile (\(TestMethodInfo _ (Sig name _)) -> name == "prove_loop_bound_from_other_key") Nothing (Just 5) False Fetch.noRpc
          >>= assertRun "the loop must not be entered, so not explored up to the bound" [(True, True)]
    , test "AssertApproxEqAbs-Pass" $ do
        let testFile = "test/contracts/pass/assertApproxEqAbs.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "AssertApproxEqAbs-Fail" $ do
        let testFile = "test/contracts/fail/assertApproxEqAbs.sol"
        let cases =
              -- concrete-only tests: all branches revert, hence (False, False)
              [ ("prove_approx_eq_abs_uint_exceeds_delta", (False, False))
              , ("prove_approx_eq_abs_uint_zero_delta_neq", (False, False))
              , ("prove_approx_eq_abs_int_exceeds_delta", (False, False))
              , ("prove_approx_eq_abs_int_min_zero_tight", (False, False))
              -- symbolic: not all branches revert
              , ("prove_approx_eq_abs_uint_symbolic_fail", (False, True))
              , ("prove_approx_eq_abs_int_symbolic_min_max", (False, False))
              ]
        forM_ cases $ \(method, expected) -> do
          executeSingleMethod testFile method >>= assertRun (unpack method) expected
    , test "AssertApproxEqRel-Pass" $ do
        let testFile = "test/contracts/pass/assertApproxEqRel.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "AssertApproxEqRel-Fail" $ do
        let testFile = "test/contracts/fail/assertApproxEqRel.sol"
        let cases =
              -- concrete-only tests: all branches revert, hence (False, False)
              [ ("prove_approx_eq_rel_uint_exceeds_delta", (False, False))
              , ("prove_approx_eq_rel_uint_b_zero_neq", (False, False))
              , ("prove_approx_eq_rel_uint_overflow_delta", (False, False))
              , ("prove_approx_eq_rel_int_exceeds_delta", (False, False))
              , ("prove_approx_eq_rel_int_b_zero_neq", (False, False))
              -- symbolic: not all branches revert
              , ("prove_approx_eq_rel_uint_symbolic_fail", (False, True))
              ]
        forM_ cases $ \(method, expected) -> do
          executeSingleMethod testFile method >>= assertRun (unpack method) expected
    , test "AssertMsg-Pass" $ do
        let testFile = "test/contracts/pass/assertMsg.sol"
        assertAllMethodsWithPrefix testFile "prove" (True, True)
    , test "AssertMsg-Fail" $ do
        -- every message/bytes overload is violated; all concrete, so all branches
        -- revert -> (False, False)
        let testFile = "test/contracts/fail/assertMsg.sol"
        assertAllMethodsWithPrefix testFile "prove" (False, False)
    , test "Panic-Source-Location" $ do
        -- Regression test for #895: panic in a called contract should not show "<source not found>"
        let testFile = "test/contracts/fail/assertPanic.sol"
        executeSingleMethod testFile "prove_panic" >>= assertRun "prove_panic" (False, False)
    ]

executeSingleMethod :: (App m, MonadMask m) => FilePath -> Text -> m (WithOutput (Bool, Bool))
executeSingleMethod file methodName = do
  (results, out) <- runForgeTestResults file (\(TestMethodInfo _ (Sig name _)) -> name == methodName)
  case results of
    [result] -> pure (result, out)
    _ -> do
      _ <- liftIO $ assertFailure ("expected exactly one method named " <> unpack methodName <> ", got " <> show (length results))
      pure ((True, True), out)

executeAllMethodsWithPrefix :: (App m, MonadMask m) => FilePath -> Text -> m (WithOutput (Bool, Bool))
executeAllMethodsWithPrefix file prefix = runForgeTest file (\(TestMethodInfo _ (Sig name _)) -> prefix `isPrefixOf` name)

assertAllMethodsWithPrefix :: (App m, MonadMask m) => FilePath -> Text -> (Bool, Bool) -> m ()
assertAllMethodsWithPrefix file prefix =
  assertAllMethods file ("prefix: " <> unpack prefix) (\(TestMethodInfo _ (Sig name _)) -> prefix `isPrefixOf` name)

assertAllTestMethodsMatching :: (App m, MonadMask m) => FilePath -> Text -> (Bool, Bool) -> m ()
assertAllTestMethodsMatching file matcher =
  assertAllMethods file ("regex: " <> unpack matcher) (\(TestMethodInfo _ (Sig name _)) -> regexMatches matcher name && "prove" `isPrefixOf` name)

assertAllMethods :: (App m, MonadMask m) => FilePath -> String -> TestMethodFilter -> (Bool, Bool) -> m ()
assertAllMethods file description methodFilter expected = do
  run@(results, _) <- runForgeTestResults file methodFilter
  liftIO $ assertBool ("no methods matching " <> description) (not $ null results)
  assertRun "test results" (replicate (length results) expected) run

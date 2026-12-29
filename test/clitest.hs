{-# LANGUAGE QuasiQuotes #-}

module Main where

{-|
Description : CLI tests

This module contains simple CLI test cases to make sure we don't accidentally
break the hevm CLI interface.

-}

import Test.Hspec
import System.Process (readProcessWithExitCode, readCreateProcessWithExitCode, proc, CreateProcess(..))
import System.Environment (getEnvironment)
import System.Exit (ExitCode(..))
import Control.Monad (forM_)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import Data.List.Split (splitOn)
import Data.Text qualified as T
import Data.String.Here
import System.FilePath ((</>))
import System.IO.Temp
import System.Directory (doesFileExist, listDirectory, removeFile)

import EVM.FeeSchedule (feeSchedule)
import EVM.Fetch qualified as Fetch
import EVM.Solidity
import EVM.Types qualified as Types
import EVM.Types (Op, GenericOp(..), Expr(Lit, LitByte))
import EVM.Assembler (assemble, assembleBytes)
import Text.Printf (printf)
import EVM.Effects
import EVM.Test.Utils

testEnv :: Env
testEnv = Env { config = defaultConfig {
  dumpQueries = False
  , dumpExprs = False
  , dumpEndStates = False
  , debug = False
  , dumpTrace = False
  , decomposeStorage = True
  , verb = 1
  } }

runForge :: FilePath -> [String] -> IO (ExitCode, String, String)
runForge = runForgeWithEnv []

-- | @extraEnv@ overrides variables of the inherited environment.
runForgeWithEnv :: [(String, String)] -> FilePath -> [String] -> IO (ExitCode, String, String)
runForgeWithEnv extraEnv testFile extraOptions = do
  withSystemTempDirectory "dapp-test" $ \root -> do
    let projectType = Foundry
    ret <- runEnv testEnv $ compileWithForge root testFile
    case ret of
      Left e -> do
        putStrLn e
        Types.internalError $ "Error compiling test file " <> show testFile <> " in directory "
          <> show root <> " using project type " <> show projectType
      Right _ -> do
        let options = ["run", "exe:hevm", "--", "test" , "--root", root] <> extraOptions
        env <- getEnvironment
        let env' = extraEnv <> filter ((`notElem` map fst extraEnv) . fst) env
        readCreateProcessWithExitCode (proc "cabal" options) { env = Just env' } ""

-- the query-*.smt2 files --smt-debug writes into the cwd
dumpedQueries :: IO [FilePath]
dumpedQueries = filter isQuery <$> listDirectory "."
  where isQuery f = "query-" `isPrefixOf` f && ".smt2" `isSuffixOf` f

-- A fixed block and the exact accounts and slots available to each test.
-- An unexpected fetch (e.g. following a second pointer) cannot reach a node.
withDesignation :: Types.Addr -> Maybe BS.ByteString -> (FilePath -> IO ()) -> IO ()
withDesignation target code act = withSystemTempDirectory "hevm-designation" $ \dir -> do
  let account bs balance = Fetch.RPCContract (Types.ByteStringS bs) 1 balance Nothing
      accounts = Map.fromList $ (0xaaa, account (designation target) 9) :
        [(target, account bs 100) | Just bs <- [code]]
      block = Types.Block (Types.LitAddr 0xcc) (Lit 2) (Lit 1) (Just (Lit 1)) (Lit 0)
                30000000 (Lit 0) (Lit 1) 65536 feeSchedule
  Fetch.saveCache dir 1 $ Fetch.FetchCache accounts (Map.singleton (0xaaa, 0) 42) (Map.singleton 1 block)
  act dir

designation :: Types.Addr -> BS.ByteString
designation target = "\xef\x01\x00" <> Types.word160Bytes target

rpcCommand :: FilePath -> String -> String -> [String] -> IO (ExitCode, String)
rpcCommand dir cmd addr args = do
  let opts = ["run", "exe:hevm", "--", cmd, "--rpc", "http://127.0.0.1:1", "--cache-dir", dir,
              "--block", "1", "--address", addr] <> args
  (status, out, err) <- readProcessWithExitCode "cabal" opts ""
  err `shouldNotContain` "CallStack"
  pure (status, out)

main :: IO ()
main = do
  hspec $
    describe "CLI" $ do
      it "hevm help works" $ do
        (_, stdout, _) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "--help"] ""
        stdout `shouldContain` "Usage: hevm"
        stdout `shouldContain` "test"
        stdout `shouldContain` "equivalence"
        stdout `shouldContain` "symbolic"
        stdout `shouldContain` "exec"
        stdout `shouldContain` "version"

      it "exec-without-rpc" $ do
        let code = asmHex [OpPush (Lit 0x123456789), OpBalance, OpPush0, OpMstore, OpPush (Lit 32), OpPush0, OpReturn]
        (exitCode, stdout, stderr) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "exec", "--code", code] ""
        exitCode `shouldBe` ExitSuccess
        stdout `shouldContain` ("Return: 0x" <> replicate 64 '0')
        stderr `shouldNotContain` "CallStack"

      describe "RPC designation" $ do
        it "jumps in the implementation, but reads the authority's address, balance, storage and EXTCODE*" $ do
          let code = assembleBytes
                [ OpPush (Lit 4), OpJump, OpStop, OpJumpdest
                , OpAddress, OpPush0, OpMstore, OpSelfbalance, OpPush (Lit 32), OpMstore
                , OpPush0, OpSload, OpPush (Lit 64), OpMstore, OpCodesize, OpPush (Lit 96), OpMstore
                , OpAddress, OpExtcodesize, OpPush (Lit 128), OpMstore
                , OpAddress, OpExtcodehash, OpPush (Lit 160), OpMstore
                , OpPush (Lit 23), OpPush0, OpPush (Lit 192), OpAddress, OpExtcodecopy
                , OpPush (Lit 1), OpPush0, OpPush (Lit 224), OpCodecopy
                , OpPush (Lit 256), OpPush0, OpReturn ]
              marker = designation 0xbbb
              expected = foldMap Types.word256Bytes [0xaaa, 10, 42, fromIntegral (BS.length code), 23, Types.keccak' marker]
                <> Types.padRight 32 marker <> Types.padRight 32 (BS.take 1 code)
          withDesignation 0xbbb (Just code) $ \dir -> do
            (status, out) <- rpcCommand dir "exec" "0xaaa" ["--value", "1"]
            status `shouldBe` ExitSuccess
            out `shouldContain` ("Return: 0x" <> Types.bsToHex expected)

        it "charges one cold or warm resolution and leaves the implementation warm for BALANCE" $ do
          withDesignation 0xbbb (Just $ assembleBytes [OpPush (Lit 0xbbb), OpBalance, OpStop]) $ \dir ->
            forM_ [([], 3103 :: Int), (["--coinbase", "0xbbb"], 203)] $ \(opts, gas) -> do
              let run n = rpcCommand dir "exec" "0xaaa" (opts <> ["--gas", show n])
              (exact, _) <- run gas
              exact `shouldBe` ExitSuccess
              (short, err) <- run (gas - 1)
              short `shouldBe` ExitFailure 2
              err `shouldContain` "OutOfGas 99 100"

        it "does not fetch past the gas gate or a second pointer, and accepts empty targets" $ do
          withDesignation 0xbbb Nothing $ \dir -> do
            (short, err) <- rpcCommand dir "exec" "0xaaa" ["--gas", "2999"]
            short `shouldBe` ExitFailure 2
            err `shouldContain` "OutOfGas 2999 3000"
          withDesignation 0xbbb (Just (designation 0xccc)) $ \dir -> do
            (failed, err) <- rpcCommand dir "exec" "0xaaa" []
            failed `shouldBe` ExitFailure 2
            err `shouldContain` "UnrecognizedOpcode 239"
          withDesignation 0xaaa Nothing $ \dir -> do
            (failed, err) <- rpcCommand dir "exec" "0xaaa" ["--gas", "100"]
            failed `shouldBe` ExitFailure 2
            err `shouldContain` "UnrecognizedOpcode 239"
          withDesignation 0xbbb (Just mempty) $ \dir -> do
            (exact, _) <- rpcCommand dir "exec" "0xaaa" ["--gas", "3000"]
            exact `shouldBe` ExitSuccess

        it "runs identity directly but not through a designation" $ do
          let args = ["--gas", "100", "--calldata", "aabb"]
          withDesignation 4 Nothing $ \dir -> do
            (status, out) <- rpcCommand dir "exec" "0xaaa" args
            status `shouldBe` ExitSuccess
            lines out `shouldContain` ["\"Return: 0x\""]
          withDesignation 4 (Just mempty) $ \dir -> do
            (status, out) <- rpcCommand dir "exec" "4" args
            status `shouldBe` ExitSuccess
            out `shouldContain` "Return: 0xaabb"

        it "explores and replays the implementation with authority storage and code identity" $ do
          -- INVALID iff calldata[0:32] == SLOAD(0) and EXTCODESIZE(ADDRESS) == 23.
          let code = assembleBytes
                [ OpPush0, OpCalldataload, OpPush0, OpSload, OpEq
                , OpAddress, OpExtcodesize, OpPush (Lit 23), OpEq, OpAnd
                , OpPush (Lit 15), OpJumpi, OpStop, OpJumpdest, OpInvalid ]
          withDesignation 0xbbb (Just code) $ \dir ->
            forM_ [[], ["--origin", "0xaaa"]] $ \opts -> do
              (status, out) <- rpcCommand dir "symbolic" "0xaaa" opts
              status `shouldBe` ExitFailure 1
              out `shouldContain` "[validated]"
              out `shouldContain` (replicate 62 '0' <> "2a")

        it "leaves raw --code, --code-file and creation tests alone" $ do
          withDesignation 0xbbb Nothing $ \dir -> do
            let file = dir </> "raw.hex"
            writeFile file (Types.bsToHex (designation 0xbbb))
            (failed, err) <- rpcCommand dir "exec" "0xaaa" ["--code-file", file]
            failed `shouldBe` ExitFailure 2
            err `shouldContain` "UnrecognizedOpcode 239"
            (collision, msg) <- rpcCommand dir "exec" "0xaaa" ["--create"]
            collision `shouldBe` ExitFailure 2
            msg `shouldContain` "AddressCollision"
            (status, out) <- rpcCommand dir "symbolic" "0xaaa" ["--code", "fe"]
            status `shouldBe` ExitFailure 1
            out `shouldContain` "[validated]"

        it "allows a code override on a fetched account without code" $ do
          withDesignation 0xbbb (Just mempty) $ \dir -> do
            let code = asmHex [OpSelfbalance, OpPush0, OpMstore, OpPush (Lit 32), OpPush0, OpReturn]
            (status, out) <- rpcCommand dir "exec" "0xbbb" ["--code", code]
            status `shouldBe` ExitSuccess
            out `shouldContain` ("Return: 0x" <> replicate 62 '0' <> "64")

      it "SLOTNUM uses the validated CLI slot independently of timestamp" $ do
        let code = asmHex [OpSlotnum, OpPush0, OpMstore, OpPush (Lit 32), OpPush0, OpReturn]
            run args = readProcessWithExitCode "cabal" (["run", "exe:hevm", "--", "exec", "--code", code, "--timestamp", "12000"] <> args) ""
        (defaultExit, defaultOut, _) <- run []
        defaultExit `shouldBe` ExitSuccess
        defaultOut `shouldContain` ("Return: 0x" <> replicate 64 '0')
        (exitCode, stdout, _) <- run ["--slot-number", "0xffffffffffffffff"]
        exitCode `shouldBe` ExitSuccess
        stdout `shouldContain` ("Return: 0x" <> replicate 48 '0' <> replicate 16 'f')
        forM_ ["-1", "18446744073709551616"] $ \bad -> do
          (invalid, _, err) <- run ["--slot-number=" <> bad]
          invalid `shouldBe` ExitFailure 1
          err `shouldContain` "uint64 slot number"

      it "SLOTNUM is symbolic by default and replayable" $ do
        let code = asmHex [OpSlotnum, OpPush (Lit 36), OpJumpi, OpStop, OpJumpdest, OpInvalid]
            run args = readProcessWithExitCode "cabal" (["run", "exe:hevm", "--", "symbolic", "--code", code] <> args) ""
        (unknown, model, _) <- run []
        unknown `shouldBe` ExitFailure 1
        model `shouldContain` "SlotNumber"
        model `shouldContain` "[validated]"
        (zero, _, _) <- run ["--slot-number", "0"]
        zero `shouldBe` ExitSuccess

      it "SLOTNUM in test setup uses the model during replay" $ do
        let file = "test/contracts/fail/slotnum-setup.sol"
        (unknown, model, _) <- runForge file []
        unknown `shouldBe` ExitFailure 1
        model `shouldContain` "SlotNumber: 0x7"
        model `shouldContain` "[validated]"
        (fixed, _, _) <- runForge file ["--slot-number", "8"]
        fixed `shouldBe` ExitSuccess

      it "blob-context" $ do
        let hash = "01" <> replicate 62 'a'
            code = asmHex [OpPush0, OpBlobhash, OpPush0, OpMstore, OpBlobBaseFee, OpPush (Lit 32), OpMstore,
                           OpPush (Lit 64), OpPush0, OpReturn]
            run args = readProcessWithExitCode "cabal" (["run", "exe:hevm", "--"] <> args) ""
        (exitCode, stdout, _) <- run ["exec", "--code", code, "--blob-hashes", "0x" <> hash, "--blobbasefee", "7"]
        exitCode `shouldBe` ExitSuccess
        stdout `shouldContain` ("Return: 0x" <> hash <> replicate 63 '0' <> "7")
        let invalidIfBlob = asmHex [OpPush0, OpBlobhash, OpPush (Lit 37), OpJumpi, OpStop, OpJumpdest, OpInvalid]
        (unknown, model, _) <- run ["symbolic", "--code", invalidIfBlob]
        unknown `shouldBe` ExitFailure 1
        model `shouldContain` "BlobHash 0"
        model `shouldContain` "[validated]"
        (noBlobs, _, _) <- run ["symbolic", "--code", invalidIfBlob, "--blob-hashes", ""]
        noBlobs `shouldBe` ExitSuccess
        (badHash, _, err) <- run ["exec", "--code", code, "--blob-hashes", "0x01"]
        badHash `shouldBe` ExitFailure 1
        err `shouldContain` "32-byte hex hash"

      it "hevm symbolic tutorial works -- FAIL" $ do
        Just symbBin <- runApp $ solcRuntime (T.pack "MyContract") (T.pack [i|
          contract MyContract {
            function simple_symb() public pure {
              uint i;
              i = 1;
              assert(i == 2);
            }
          }
        |])
        let symbHex = Types.bsToHex symbBin
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--code", symbHex] ""
        stdout `shouldContain` "Discovered the following"
        exitCode `shouldBe` ExitFailure 1

        (exitCode2, stdout2, _) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--code", symbHex, "--sig", "nonexistent()"] ""
        stdout2 `shouldContain` "QED"
        exitCode2 `shouldBe` ExitSuccess

      it "hevm equivalence tutorial works -- FAIL" $ do
        let torun = splitOn " " "equivalence --code-a 60003560000260005260016000f3 --code-b 7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff60005260016000f3"
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal" (["run", "exe:hevm", "--" ] ++ torun) ""
        stdout `shouldContain` "Not equivalent"
        stdout `shouldContain` "FAIL"
        exitCode `shouldBe` ExitFailure 1

      it "equivalence-cex-with-balance" $ do
        -- A returns SELFBALANCE, B returns 0
        let torun = splitOn " " "equivalence --code-a 4760005260206000f3 --code-b 600060005260206000f3"
        (exitCode, stdout, stderr) <- readProcessWithExitCode "cabal" (["run", "exe:hevm", "--" ] ++ torun) ""
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "Balance (SymAddr \"entrypoint\")"
        stdout `shouldContain` "[validated]"
        exitCode `shouldBe` ExitFailure 1

      it "equivalence-cex-with-sig" $ do
        let torun = splitOn " " "equivalence --code-a 6004355f5500 --code-b 600760043514600435015f5500 --sig f(uint256)"
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal" (["run", "exe:hevm", "--" ] ++ torun) ""
        stdout `shouldContain` "Not equivalent"
        stdout `shouldContain` "0xb3de648b0000000000000000000000000000000000000000000000000000000000000007"
        stdout `shouldContain` "[validated]"
        exitCode `shouldBe` ExitFailure 1

      it "equivalence-cex-with-calldata" $ do
        let torun = splitOn " " "equivalence --code-a 6004355f5500 --code-b 600760043514600435015f5500 --calldata b3de648b0000000000000000000000000000000000000000000000000000000000000007"
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal" (["run", "exe:hevm", "--" ] ++ torun) ""
        stdout `shouldContain` "Not equivalent"
        stdout `shouldNotContain` "Empty"
        stdout `shouldContain` "[validated]"
        exitCode `shouldBe` ExitFailure 1

      it "hevm equivalence tutorial works -- PASS" $ do
        Just a <- runApp $ solcRuntime (T.pack "MyContract") (T.pack [i|
          contract MyContract {
            mapping (address => uint) balances;
            function my_adder(address recv, uint amt) public {
              if (balances[recv] + amt >= 100) { revert(); }
              balances[recv] += amt;
            }
          }
        |])
        let aHex = Types.bsToHex a
        Just b <- runApp $ solcRuntime (T.pack "MyContract") (T.pack [i|
          contract MyContract {
            mapping (address => uint) balances;
            function my_adder(address recv, uint amt) public {
              if (balances[recv] + amt >= 100) { revert(); }
              balances[recv] += amt/2;
              balances[recv] += amt/2;
              if (amt % 2 != 0) balances[recv]++;
            }
          }
        |])
        let bHex = Types.bsToHex b
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal" (["run", "exe:hevm", "--", "equivalence" , "--code-a", aHex, "--code-b", bHex ]) ""
        stdout `shouldContain` "No discrepancies found"
        stdout `shouldContain` "PASS"
        exitCode `shouldBe` ExitSuccess

      it "hevm concrete tutorial works" $ do
        let torun = splitOn " " "exec --code 0x647175696e6550383480393834f3 --gas 0xff"
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal" (["run", "exe:hevm", "--" ] ++ torun) ""
        stdout `shouldContain` "Return: 0x64"
        exitCode `shouldBe` ExitSuccess

      it "empty solver is always unknown" $ do
        Just c <- runApp $ solcRuntime (T.pack "C") (T.pack [i|
           contract C {
             function myfun(uint a) public returns (uint) {
                 uint ret = 4*a;
                 assert(ret == 4);
                 return ret;
             }
           }
          |])
        let hexStr = Types.bsToHex c
        (_, stdout, _) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--solver", "empty", "--code", hexStr] ""
        stdout `shouldContain` "SMT solver says: Result unknown by SMT solver"

      it "print-state-merge-debug" $ do
        Just c <- runApp $ solcRuntime (T.pack "C") (T.pack [i|
          contract C {
            function f(uint256 x) public pure {
              unchecked {
              uint256 result = 1;
              if (x & 0x1 != 0) result = result * 2;
              if (x & 0x2 != 0) result = result * 3;
              if (x & 0x4 != 0) result = result * 6;
              if (x & 0x8 != 0) result = result * 8;
              assert(result > 1);
              }
            }
          }
          |])
        let hexStr = Types.bsToHex c
        (exitCode, stdout, stderr) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--debug", "--solver", "bitwuzla", "--code", hexStr] ""
        (T.count "Merged forward jump at addr:" (T.pack stderr)) `shouldBe` 4
        stdout `shouldContain` "Discovered the following"
        exitCode `shouldBe` (ExitFailure 1)

      it "print-state-merge-debug-lines" $ do
        (exitCode, stdout, stderr) <- runForge "test/contracts/fail/merge-test.sol" ["--debug"]
        (T.count "Merged forward jump in file" (T.pack stderr)) `shouldBe` 4
        stdout `shouldContain` "Counterexample:"
        exitCode `shouldBe` (ExitFailure 1)
      it "crash-of-hevm" $ do
        let hexStrA = "608060405234801561001057600080fd5b506004361061002b5760003560e01c8063efa2978514610030575b600080fd5b61004361003e3660046102ad565b610045565b005b60006100508561007a565b9050600061005d866100a8565b905080821461006e5761006e61034c565b50505050505050505050565b600061008761032e6103aa565b8261009457610197610098565b61013e5b6100a291906103e2565b92915050565b60006100b561032e6103aa565b6100be906103aa565b6100c7906103aa565b82806100d1575060005b806100da575060005b61013157605a6100ea60006103aa565b6100f3906103aa565b6100ff6001605a610404565b61010b6001605a610404565b61011891166101976103e2565b6101229190610493565b61012c9190610493565b610149565b604061013f8161013e6103e2565b6101499190610493565b61015391906103e2565b61016061032e60006103e2565b83801561016b575060015b15801590610177575060015b80156101a05750831515801561018b575060015b15158015610197575060015b806101a0575060005b610251576101976101b3605a602d610493565b602d60006101c2600182610493565b6101cd906001610404565b6101d8906001610404565b6101e1906103aa565b6101ea906103aa565b6101f491906103e2565b6101ff90605a610404565b604e61020c8160016103e2565b6102169190610493565b61022490600116605a610404565b1661022e906103aa565b61023891906103e2565b6102429190610493565b61024c9190610493565b610283565b604561025f8161013e6103e2565b6102699190610493565b60456102778161013e6103e2565b6102819190610493565b165b61028d91906103e2565b1692915050565b80358015155b81146100a257600080fd5b80358061029a565b600080600080600080600080610100898b0312156102ca57600080fd5b6102d48a8a610294565b97506102e38a60208b01610294565b96506102f28a60408b016102a5565b95506103018a60608b016102a5565b94506103108a60808b01610294565b935061031f8a60a08b016102a5565b925061032e8a60c08b01610294565b915061033d8a60e08b016102a5565b90509295985092959890939650565b7f4e487b7100000000000000000000000000000000000000000000000000000000600052600160045260246000fd5b7f4e487b7100000000000000000000000000000000000000000000000000000000600052601160045260246000fd5b60007f800000000000000000000000000000000000000000000000000000000000000082036103db576103db61037b565b5060000390565b818103600083128015838313168383129190911617156100a2576100a261037b565b60008261043a577f4e487b7100000000000000000000000000000000000000000000000000000000600052601260045260246000fd5b7f800000000000000000000000000000000000000000000000000000000000000082147fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8414161561048e5761048e61037b565b500590565b80820160008212801584831290811690159190911617156100a2576100a261037b56fea26469706673582212200a37769e5bf4b8b890caac8ab643126d55feb821a0201d2f674203f23fa666ad64736f6c634300081e0033"

        (exitCode, _, stderr) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--code", hexStrA] ""
        stderr `shouldNotContain` "CallStack"
        exitCode `shouldBe` ExitSuccess

      -- both should fail with address 0x1234 -- a SPECIFIC address, not a ranomly generated one
      it "keccak-assumptions-setup" $ do
        (exitCode, stdout, stderr) <- runForge "test/contracts/fail/keccak-preimage-setup.sol" []
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[validated]"
        stdout `shouldContain` "0x0000000000000000000000000000000000001234"
        exitCode `shouldBe` (ExitFailure 1)
      it "keccak-assumptions-constructor" $ do
        (exitCode, stdout, stderr) <- runForge "test/contracts/fail/keccak-preimage-constructor.sol" []
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[validated]"
        stdout `shouldContain` "0x0000000000000000000000000000000000001234"
        exitCode `shouldBe` (ExitFailure 1)
      it "honours Foundry's allow_internal_expect_revert setting" $ do
        (exitCode, stdout, _) <- runForgeWithEnv [("FOUNDRY_ALLOW_INTERNAL_EXPECT_REVERT", "true")]
          "test/contracts/fail/expectRevert.sol" ["--match", "prove_expectRevert_body_revert_matches"]
        stdout `shouldContain` "[PASS]"
        stdout `shouldContain` "prove_expectRevert_body_revert_matches"
        exitCode `shouldBe` ExitSuccess
      it "keccak-wrong-preimage" $ do
        (exitCode, stdout, stderr) <- runForge "test/contracts/fail/keccak-wrong-preimage.sol" []
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[not reproducible]"
        exitCode `shouldBe` (ExitFailure 1)
      it "only-deployed-contracts" $ do
        (_, stdout, stderr) <- runForge "test/contracts/pass/only-deployed-contracts.sol" ["--only-deployed"]
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[PASS]"
      it "only-deployed-contracts-force-addr" $ do
        (_, stdout, stderr) <- runForge "test/contracts/pass/only-deployed-force-addr.sol" ["--only-deployed"]
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[FAIL]"
        stdout `shouldContain` "[validated]"
        stderr `shouldNotContain` "not reproducible"
      it "non-utf8-locale" $ do
        (exitCode, stdout, stderr) <- runForgeWithEnv [("LC_ALL", "C"), ("LANG", "C")] "test/contracts/pass/dsProvePass.sol" ["--match", "prove_trivial"]
        stderr `shouldContain` "hevm: done test"
        stderr `shouldNotContain` "cannot encode character"
        stdout `shouldContain` "[PASS]"
        exitCode `shouldBe` ExitSuccess
      it "non-utf8-locale-cex" $ do
        -- the counterexample is printed as «hi», which is not ASCII
        (exitCode, stdout, stderr) <- runForgeWithEnv [("LC_ALL", "C"), ("LANG", "C")] "test/contracts/fail/non-utf8-cex.sol" []
        stderr `shouldNotContain` "cannot encode character"
        stdout `shouldContain` "[FAIL]"
        stdout `shouldContain` "calldata: prove_bytes("
        stdout `shouldContain` "hi"
        exitCode `shouldBe` ExitFailure 1
      it "should-fail" $ do
        (_, stdout, stderr) <- runForge "test/contracts/fail/should-fail.sol" []
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[FAIL]"
        stdout `shouldContain` "[validated]"
      -- the message of a symbolic assertion shows the replay's values, not expressions
      it "symbolic-assert-message" $ do
        (_, stdout, stderr) <- runForge "test/contracts/fail/symbolic-assert-message.sol" []
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "[validated]"
        stdout `shouldContain` "assertion failed: 2994 > 2000"
      it "dump unsolved" $ do
        -- Force an unknown result without depending on solver speed.
        Just c <- runApp $ solcRuntime (T.pack "C") (T.pack [i|
           contract C {
             function stuff(uint a, uint b) public returns (uint) {
                 uint c = 0;
                 unchecked {
                 c = (a * b) % 982374892374389278894734;
                 }
                 assert (c != 278198683154907855159120);
                 return c;
             }
           }
          |])
        let hexStr = Types.bsToHex c
        (_, stdout, stderr) <- readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--code", hexStr, "--solver", "empty", "--dump-unsolved", "."] ""
        stderr `shouldNotContain` "CallStack"
        stdout `shouldContain` "SMT solver says: Result unknown by SMT solver"
        let filename = "query-unsolved-0.smt2"
        fileExists <- doesFileExist filename
        shouldBe fileExists True
        removeFile filename
      -- the empty solver answers without spawning a process, so queries can be
      -- dumped on a machine with no solver installed
      it "empty-solver-dumps-queries" $ do
        Just c <- runApp $ solcRuntime (T.pack "C") (T.pack [i|
           contract C {
             function stuff(uint a, uint b) public {
                 assert (a * b != 5);
             }
           }
          |])
        let hexStr = Types.bsToHex c
        (_, _, stderr) <- readProcessWithExitCode "cabal"
          ["run", "exe:hevm", "--", "symbolic", "--code", hexStr, "--solver", "empty", "--smt-debug"] ""
        stderr `shouldNotContain` "CallStack"
        dumped <- dumpedQueries
        mapM_ removeFile dumped
        dumped `shouldContain` ["query-0.smt2"]
      -- with the default solver, which the library tests do not use
      it "abstract-arith" $ do
        Just c <- runApp $ solcRuntime (T.pack "C") (T.pack [i|
           contract C {
             function stuff(uint a, uint b, uint d) public {
                 require(a <= b);
                 uint p;
                 uint q;
                 assembly { p := div(a, d) q := div(b, d) }
                 assert(p <= q);
             }
           }
          |])
        let hexStr = Types.bsToHex c
        (_, stdout, stderr) <- readProcessWithExitCode "cabal"
          ["run", "exe:hevm", "--", "symbolic", "--code", hexStr, "--smt-debug"] ""
        stderr `shouldNotContain` "CallStack"
        dumped <- dumpedQueries
        mapM_ removeFile dumped
        stdout `shouldContain` "QED"
        filter ("-refined.smt2" `isSuffixOf`) dumped `shouldNotBe` []
      -- a failing run leaves through an exit exception, which must not skip the summary
      it "solver-summary" $ do
        let summarised body = do
              Just c <- runApp $ solcRuntime (T.pack "C") (T.pack ("contract C { function stuff(uint x, uint y) public { " <> body <> " } }"))
              readProcessWithExitCode "cabal"
                ["run", "exe:hevm", "--", "symbolic", "--code", Types.bsToHex c, "--verb", "2"] ""
        (passCode, passOut, _) <- summarised "unchecked { require(x < y); assert(x ^ y != 0); }"
        passCode `shouldBe` ExitSuccess
        passOut `shouldContain` "Queries answered:"
        (failCode, failOut, _) <- summarised "unchecked { assert(x + y != 5); }"
        failCode `shouldBe` ExitFailure 1
        failOut `shouldContain` "Queries answered:"
        (_, quietOut, _) <- do
          Just c <- runApp $ solcRuntime (T.pack "C") (T.pack "contract C { function stuff(uint x, uint y) public { unchecked { assert(x + y != 5); } } }")
          readProcessWithExitCode "cabal" ["run", "exe:hevm", "--", "symbolic", "--code", Types.bsToHex c] ""
        quietOut `shouldNotContain` "Queries answered:"
      it "symbolic-partial-is-not-qed" $ do
        -- loops 10 times before INVALID, more than --max-concrete-iterations;
        -- OpPush assembles to PUSH32, so the loop head is at 33 and the body at 104
        let loop = asmHex
              [ OpPush (Lit 0), OpJumpdest
              , OpDup 1, OpPush (Lit 10), OpGt, OpPush (Lit 104), OpJumpi
              , OpInvalid
              , OpJumpdest, OpPush (Lit 1), OpAdd, OpPush (Lit 33), OpJump ]
        (exitCode, stdout, _) <- readProcessWithExitCode "cabal"
          ["run", "exe:hevm", "--", "symbolic", "--max-concrete-iterations", "5", "--code", loop] ""
        exitCode `shouldBe` ExitFailure 1
        stdout `shouldNotContain` "QED"
        stdout `shouldContain` "[WARNING]"
      it "symbolic-create-runs-initcode" $ do
        (symCode, symOut, _) <- readProcessWithExitCode "cabal"
          ["run", "exe:hevm", "--", "symbolic", "--create", "--code", asmHex [OpInvalid]] ""
        symCode `shouldBe` ExitFailure 1
        symOut `shouldNotContain` "QED"
        (_, execOut, _) <- readProcessWithExitCode "cabal"
          ["run", "exe:hevm", "--", "exec", "--create", "--code", asmHex [OpInvalid]] ""
        execOut `shouldContain` "UnrecognizedOpcode"
      it "symbolic-block-fields" $ do
        -- INVALID iff the field is nonzero; OpPush assembles to PUSH32, so the JUMPDEST is at 36
        let code op = asmHex [op, OpPush (Lit 36), OpJumpi, OpStop, OpJumpdest, OpInvalid]
            run args = readProcessWithExitCode "cabal" (["run", "exe:hevm", "--", "symbolic"] <> args) ""
        forM_ [OpNumber, OpBaseFee, OpPrevRandao] $ \op -> do
          (exitCode, stdout, _) <- run ["--code", code op]
          exitCode `shouldBe` ExitFailure 1
          stdout `shouldContain` "Block Context"
        (exitCode, _, _) <- run ["--code", code OpNumber, "--number", "0"]
        exitCode `shouldBe` ExitSuccess
      it "early-abort" $ do
        (exitCode, stdout, stderr) <- runForge "test/contracts/pass/early-abort.sol" ["--max-iterations", "1000"]
        stderr `shouldNotContain` "CallStack"
        stderr `shouldNotContain` "blocked indefinitely"
        stdout `shouldContain` "[FAIL]"
        stdout `shouldNotContain` "all branches reverted"
        stdout `shouldNotContain` "partially explore"
        exitCode `shouldBe` (ExitFailure 1)
      it "no-early-abort" $ do
        (exitCode, stdout, stderr) <- runForge "test/contracts/pass/early-abort.sol" ["--max-iterations", "1000", "--no-early-abort"]
        stderr `shouldNotContain` "CallStack"
        length (filter (isInfixOf "Counterexample:") (lines stdout)) `shouldSatisfy` (> 1)
        exitCode `shouldBe` (ExitFailure 1)
      it "rpc-cache" $ do
        (_, stdout, stderr) <- runForge "test/contracts/fail/rpc-test.sol"
          ["--rpc", "http://mock.mock", "--prefix", "test_attack_symbolic"
          , "--number", "10307563", "--cache-dir", "test/contracts/fail/"]
        stdout `shouldContain` "[FAIL]"
        stderr `shouldNotContain` "CallStack"
      it "rpc-cache-fork-storage" $ do
        (_, stdout, stderr) <- runForge "test/contracts/fail/rpc-fork-storage.sol"
          ["--rpc", "http://mock.mock", "--number", "16198552", "--cache-dir", "test/contracts/fail/"]
        let result status name = any (\l -> status `isInfixOf` l && name `isInfixOf` l) (lines stdout)
        stderr `shouldNotContain` "CallStack"
        stdout `shouldNotContain` "partially explore"
        mapM_ (\name -> (name, result "[PASS]" name) `shouldBe` (name, True))
          [ "prove_concrete_mapping_read", "prove_account_fields", "prove_transfer_over_fetched_storage"
          , "prove_nested_mapping_allowance", "prove_multiple_contracts_and_packed_slot" ]
        result "[FAIL]" "prove_fail_overdraft_reverts" `shouldBe` True
        stdout `shouldContain` "[validated]"

asmHex :: [Op] -> String
asmHex = concatMap byte . assemble
  where
    byte (LitByte b) = printf "%02x" b
    byte b = error $ "symbolic byte: " <> show b

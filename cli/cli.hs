-- Main file of the hevm CLI program

{-# LANGUAGE CPP #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE OverloadedStrings #-}

module Main where

import Control.Monad (when, forM, forM_, unless)
import Control.Monad.State.Strict (runStateT)
import Control.Monad.ST (stToIO)
import Control.Monad.IO.Unlift
import Control.Exception (try, IOException)
import Data.ByteString (ByteString)
import qualified Data.ByteString.Lazy as BS
import Data.ByteString.Builder (toLazyByteString)
import qualified Data.ByteString.Char8 as BC
import Data.DoubleWord (Word256)
import Data.List (intercalate)
import Data.Maybe (fromMaybe, mapMaybe, fromJust, isNothing, isJust)
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Data.Version (showVersion)
import Data.Word (Word64)
#ifdef GIT_INFO
import GitHash
#endif
import Numeric.Natural (Natural)
import Optics.Core ((&), set)
import Options.Generic as OptionsGeneric
import Options.Applicative as Options
import Paths_hevm qualified as Paths
import System.Directory (getXdgDirectory, XdgDirectory(..), withCurrentDirectory, getCurrentDirectory, doesDirectoryExist, makeAbsolute, findExecutable)
import System.FilePath ((</>))
import System.Exit (exitFailure, exitSuccess, exitWith, ExitCode(..))
import System.IO (hFlush, stdout, stderr, hGetEncoding, hSetEncoding, mkTextEncoding)
import Data.List.Split (splitOn)
import Text.Read (readMaybe)
import JSONL (jsonlBuilder, jsonLine)

import EVM (initialContract, abstractContract, makeVm, defaultVMOpts, amsterdamCodeSize, initCodeLimit)
import EVM.ABI (Sig(..))
import EVM.Blob (maxBlobsPerTx)
import EVM.Debugger (newSession, setSnapshotInterval, snapshotInterval)
import EVM.Debugger.Server (serveSession, withProgressServer, announce, defaultDebuggerPort)
import EVM.Dapp (dappInfo, DappInfo, emptyDapp, TestMethodInfo(..))
import EVM.Expr qualified as Expr
import EVM.Concrete qualified as Concrete
import EVM.Fetch qualified as Fetch
import EVM.Format (hexByteString, strip0x, formatExpr, indent)
import EVM.Solidity
import EVM.Solvers
import EVM.Stepper qualified
import EVM.SymExec
import EVM.CexReplay
import EVM.Equivalence
import EVM.Transaction qualified
import EVM.Types hiding (word, Env, Symbolic)
import EVM.Types qualified
import EVM.UnitTest
import EVM.Effects
import EVM.Expr (maybeLitWordSimp, maybeLitAddrSimp)
import EVM.Progress (withProgress, ProgressOpts(..))
import EVM.Progress qualified as Progress
import EVM.Tracing (interpretWithTrace, VMTraceStepResult(..))

data AssertionType = DSTest | Forge
  deriving (Eq, Show, Read)

projectTypeParser :: Parser ProjectType
projectTypeParser = option auto (long "project-type" <> showDefault <> value Foundry <> help "Is this a CombinedJSON or Foundry project")

sigParser :: Parser (Maybe Text)
sigParser = (optional $ strOption $ long "sig" <> help "Signature of types to decode/encode")

argParser :: Parser [String]
argParser = (many $ strOption $ long "arg" <> help "Value(s) to encode. Can be given multiple times, once for each argument")

createParser :: Parser Bool
createParser = switch $ long "create" <> help "Tx: creation"

rpcParser :: Parser (Maybe URL)
rpcParser = (optional $ strOption $ long "rpc" <> help "Fetch state from a remote node")

data CommonOptions = CommonOptions
  { askSmtIterations ::Integer
  , loopDetectionHeuristic ::LoopHeuristic
  , noDecompose   ::Bool
  , solver        ::Text
  , debug         ::Bool
  , calldata      ::Maybe ByteString
  , trace         ::Bool
  , verb          ::Int
  , root          ::Maybe String
  , assertionType ::AssertionType
  , smtTimeout    ::Natural
  , smtBranchTimeout ::Natural
  , smtMemory     ::Natural
  , smtDebug      ::Bool
  , dumpUnsolved  ::Maybe String
  , numSolvers    ::Maybe Natural
  , maxIterations ::Integer
  , maxConcreteIterations ::Integer
  , promiseNoReent::Bool
  , maxBufSize    ::Int
  , maxWidth      ::Int
  , maxMemArgSplit ::Int
  , maxDepth      ::Maybe Int
  , noSimplify    ::Bool
  , onlyDeployed  ::Bool
  , cacheDir      ::Maybe String
  , noRpcCache    ::Bool
  , noEarlyAbort  ::Bool
  , mergeMaxBudget :: Int
  , maxDynSize    ::Int
  , noAbstractArith ::Bool
  , noHashCons    ::Bool
  , progressLog   ::Maybe FilePath
  , progressExprs ::Bool
  , noProgress    ::Bool
  , interactive   ::Bool
  , serve         ::Bool
  , port          ::Int
  , snapshotEvery ::Int
  , checkStaticBranches ::Bool
  , keccakDistanceAll ::Bool
  , keccakDistance ::Natural
  }

commonOptions :: Parser CommonOptions
commonOptions = CommonOptions
  <$> option auto ( long "ask-smt-iterations" <> value 1 <>
    help "Number of times we may revisit a particular branching point before we consult the smt solver to check reachability")
  <*> option auto (long "loop-detection-heuristic" <> showDefault <> value StackBased <>
    help "Which heuristic should be used to determine if we are in a loop: StackBased or Naive")
  <*> (switch $ long "no-decompose"         <> help "Don't decompose storage slots into separate arrays")
  <*> (strOption $ long "solver"            <> value "bitwuzla" <> help "Used SMT solver: bitwuzla (default), z3, or cvc5")
  <*> (switch $ long "debug"                <> help "Debug printing of internal behaviour, and dump internal expressions")
  <*> (optional $ strOption $ long "calldata" <> help "Tx: calldata")
  <*> (switch $ long "trace"                <> help "Dump trace")
  <*> (option auto $ long "verb"            <> showDefault <> value 1 <> help "Append call trace: {1} failures {2} all {3} also log progress to hevm-progress.jsonl {4} also log solver expressions there")
  <*> (optional $ strOption $ long "root"   <> help "Path to  project root directory")
  <*> (option auto $ long "assertion-type"  <> showDefault <> value Forge <> help "Deprecated, has no effect: failing assertions are detected both by reverts and by the fail flag that forge-std's fail() and DSTest set")
  <*> (option auto $ long "smt-timeout"     <> value 300 <> help "Timeout given to SMT solver in seconds")
  <*> (option auto $ long "smt-branch-timeout" <> showDefault <> value 20 <> help "Timeout in seconds for the SMT queries that decide which branches to explore, at most --smt-timeout. A branch the solver cannot decide is explored on both sides")
  <*> (option auto $ long "smt-memory"      <> value defMemLimit <> help "Maximum memory limit for SMT solver in MB. Only available on Linux")
  <*> (switch $ long "smt-debug"            <> help "Print smt queries sent to the solver")
  <*> (optional $ strOption $ long "dump-unsolved" <> help "Dump unsolved SMT queries to this (relative) path")
  <*> (optional $ option auto $ long "num-solvers" <> help "Number of solver instances to use (default: number of cpu cores, at most half the available memory divided by --smt-memory)")
  <*> (option auto $ long "max-iterations"  <> showDefault <> value 5 <> help "Number of times we may revisit a particular branching point. For no bound, set -1")
  <*> (option auto $ long "max-concrete-iterations" <> showDefault <> value 10000 <> help "Number of times we may revisit a branching point whose condition is concrete, e.g. in a loop over fetched state. Gas is not tracked, so this stops loops that never end. For no bound, set -1")
  <*> (switch $ long "promise-no-reent"     <> help "Promise no reentrancy is possible into the contract(s) being examined")
  <*> (option auto $ long "max-buf-size"    <> value 24 <> help "Maximum size of buffers such as calldata and returndata in exponents of 2 (default: 24, i.e. 16 MB, more than gas limits allow)")
  <*> (option auto $ long "max-width"      <> showDefault <> value 100 <> help "Max number of concrete values to explore when encountering a symbolic value. This is a form of branch width limitation per symbolic value")
  <*> (option auto $ long "max-mem-arg-split" <> showDefault <> value 8 <> help "Max number of values of a subterm that a memory offset or size depends on, e.g. a short dynamic argument's length, to explore one path each with that value substituted, so memory stays concrete. 0 disables it")
  <*> (optional $ option auto $ long "max-depth" <> help "Limit maximum depth of branching during exploration (default: unlimited)")
  <*> (switch $ long "no-simplify" <> help "Don't perform simplification of expressions")
  <*> (switch $ long "only-deployed" <> help "When trying to resolve unknown addresses, only use addresses of deployed contracts")
  <*> (optional $ strOption $ long "cache-dir" <> help "Directory to save and load the RPC cache in (default: the user's cache directory, for runs at a fixed block)")
  <*> (switch $ long "no-rpc-cache" <> help "Don't save or load fetched state in the user's cache directory")
  <*> (switch $  long "no-early-abort" <> help "Keep exploring after the first counterexample, to find all of them. By default, exploration stops at the first one")
  <*> (option auto $ long "merge-max-budget" <> showDefault <> value 100 <> help "Max instructions for speculative merge exploration during path merging")
  <*> (option auto $ long "max-dyn-size" <> showDefault <> value 64 <> help "Max length of dynamic symbolic arguments: bytes for bytes and string, elements for arrays")
  <*> (switch $  long "no-abstract-arith" <> help "Don't abstract symbolic multiplication and division as uninterpreted functions with sound lemmas; use native bitvector arithmetic instead")
  <*> (switch $ long "no-hash-cons" <> help "Don't hash-cons (share equal subterms of) the symbolic VM state during exploration")
  <*> (optional $ strOption $ long "progress-log" <> help "Write a JSONL log of interpreter and solver progress to this file (default with --verb 3: hevm-progress.jsonl)")
  <*> (switch $ long "progress-exprs" <> help "Also log the expressions and path conditions sent to the solver in the progress log (implied by --verb 4)")
  <*> (switch $ long "no-progress" <> help "Don't show the live status line on stderr")
  <*> (switch $ long "interactive" <> help "Debug interactively: step through the run, forward and back, served over HTTP on localhost")
  <*> (switch $ long "serve" <> help "Serve the progress of the run over HTTP on localhost, at /progress")
  <*> (option auto $ long "port" <> showDefault <> value defaultDebuggerPort <> help "Port for --interactive and --serve, 0 picks a free one")
  <*> (option auto $ long "interactive-snapshot-every" <> showDefault <> value snapshotInterval <> help "Steps between the debugger's snapshots: fewer make going back faster and use more memory")
  <*> (switch $ long "check-static-branches" <> help "Slow: ask the solver about every branch that exploration decides by simplification alone. A dropped side that is reachable is an error; a side kept that the solver rules out is logged as a static-missed event in the progress log, and counted per location in its summary")
  <*> (switch $ long "keccak-distance-all" <> help "Assume that the results of every two keccaks of different inputs are at least --keccak-distance apart. By default only keccaks used as storage slots are, which keeps the fields of different mappings and arrays apart: the assumption costs two 256-bit subtractions per pair of keccaks")
  <*> (option auto $ long "keccak-distance" <> showDefault <> value 256 <> help "Assume that the keccaks used as storage slots are at least this far apart. Raise it above the number of storage slots of the longest array to avoid false counterexamples")

data CommonExecOptions = CommonExecOptions
  { address       ::Maybe Addr
  , caller        ::Maybe Addr
  , origin        ::Maybe Addr
  , coinbase      ::Maybe Addr
  , value         ::Maybe W256
  , nonce         ::Maybe Word64
  , gas           ::Maybe Word64
  , number        ::Maybe W256
  , timestamp     ::Maybe W256
  , slotNumber    ::Maybe W256
  , basefee       ::Maybe W256
  , blobbasefee   ::Maybe W256
  , blobHashes    ::Maybe [W256]
  , priorityFee   ::Maybe W256
  , gaslimit      ::Maybe Word64
  , gasprice      ::Maybe W256
  , maxcodesize   ::Maybe W256
  , prevRandao    ::Maybe W256
  , chainid       ::Maybe W256
  , rpc           ::Maybe URL
  , block         ::Maybe W256
}

slotNumberParser :: Parser (Maybe W256)
slotNumberParser = optional $ option (eitherReader readSlot) $
  long "slot-number" <> help "Block: uint64 SLOTNUM (overrides RPC; default zero for exec, symbolic otherwise)"
  where
    readSlot s = case readMaybe s :: Maybe Integer of
      Just n | n >= 0 && n <= toInteger (maxBound :: Word64) -> Right (fromInteger n)
      _ -> Left "expected a uint64 slot number"

commonExecOptions :: Parser CommonExecOptions
commonExecOptions = CommonExecOptions
  <$> (optional $ option auto $ long "address"       <> help "Tx: address")
  <*> (optional $ option auto $ long "caller"        <> help "Tx: caller")
  <*> (optional $ option auto $ long "origin"        <> help "Tx: origin")
  <*> (optional $ option auto $ long "coinbase"      <> help "Block: coinbase")
  <*> (optional $ option auto $ long "value"         <> help "Tx: Eth amount")
  <*> (optional $ option auto $ long "nonce"         <> help "Nonce of origin")
  <*> (optional $ option auto $ long "gas"           <> help "Tx: gas amount")
  <*> (optional $ option auto $ long "number"        <> help "Block: number")
  <*> (optional $ option auto $ long "timestamp"     <> help "Block: timestamp")
  <*> slotNumberParser
  <*> (optional $ option auto $ long "basefee"       <> help "Block: base fee")
  <*> (optional $ option (eitherReader readBlobFee) $ long "blobbasefee" <> help "Block: blob base fee (overrides the RPC price derived with Amsterdam parameters)")
  <*> (optional $ option (eitherReader readBlobHashes) $ long "blob-hashes" <> help "Tx: comma-separated versioned hashes, empty for no blobs (default: none for exec, unknown for symbolic)")
  <*> (optional $ option auto $ long "priority-fee"  <> help "Tx: priority fee")
  <*> (optional $ option auto $ long "gaslimit"      <> help "Tx: gas limit")
  <*> (optional $ option auto $ long "gasprice"      <> help "Tx: gas price")
  <*> (optional $ option auto $ long "maxcodesize"   <> help "Override the 65536-byte code limit (initcode limit is twice this value)")
  <*> (optional $ option auto $ long "prev-randao"   <> help "Block: prevRandao")
  <*> (optional $ option auto $ long "chainid"       <> help "Env: chainId")
  <*> rpcParser
  <*> (optional $ option auto $ long "block"         <> help "Block state is be fetched from")
  where
    readBlobFee s = case readMaybe s :: Maybe Integer of
      Just n | n > 0 && n <= toInteger (maxBound :: W256) -> Right (fromInteger n)
      _ -> Left "expected a positive uint256 blob base fee"
    readBlobHashes "" = Right []
    readBlobHashes s
      | length hashes > maxBlobsPerTx = Left "too many blob hashes"
      | otherwise = traverse readHash hashes
      where
        hashes = splitOn "," s
        readHash h = case hexByteString (strip0x (BC.pack h)) of
          Just bytes | BC.length bytes == 32 && BC.head bytes == '\x01' -> Right (EVM.Types.word bytes)
          _ -> Left "expected a 32-byte hex hash with version byte 01"

checkInitCode :: App m => CommonExecOptions -> Contract -> m ()
checkInitCode opts contract = case contract.code of
  InitCode bytes _ | fromIntegral (BC.length bytes) > limit -> liftIO $ do
    putStrLn $ "Error: initcode exceeds " <> show limit <> " bytes"
    exitFailure
  _ -> pure ()
  where
    limit = initCodeLimit $ fromMaybe amsterdamCodeSize opts.maxcodesize

checkBlobCreation :: App m => CommonExecOptions -> Bool -> m ()
checkBlobCreation opts create = when (create && maybe False (not . null) opts.blobHashes) $ liftIO $ do
  putStrLn "Error: blob transactions cannot create contracts"
  exitFailure

data CommonFileOptions = CommonFileOptions
 { code        ::Maybe ByteString
 , codeFile    ::Maybe String
 }

commonFileOptions :: Parser CommonFileOptions
commonFileOptions = CommonFileOptions
  <$> (optional $ strOption $ long "code" <> help "Program bytecode")
  <*> (optional $ strOption $ long "code-file" <> help "Program bytecode in a file")

data TestOptions = TestOptions
  { projectType   ::ProjectType
  , rpc           ::Maybe URL
  , number        ::Maybe W256
  , slotNumber    ::Maybe W256
  , match         ::Maybe Text
  , prefix        ::Text
  , ffi           ::Bool
  , allowInternalExpectRevert :: Bool
  , invariantDepth ::Int
  }

testOptions :: Parser TestOptions
testOptions = TestOptions
  <$> projectTypeParser
  <*> rpcParser
  <*> (optional $ option auto $ long "number" <> help "Block: number")
  <*> slotNumberParser
  <*> (optional $ strOption $ long "match" <> help "Test case filter - only run methods matching regex")
  <*> (strOption $ long "prefix"  <> showDefault <> value "prove" <> help "Prefix for test cases to prove")
  <*> (switch $ long "ffi" <> help "Allow the usage of the hevm.ffi() cheatcode (WARNING: this allows test authors to execute arbitrary code on your machine)")
  <*> (switch $ long "allow-internal-expect-revert" <> help "Allow vm.expectRevert to match a revert at the same call depth (Foundry's allow_internal_expect_revert)")
  <*> (option auto $ long "invariant-depth" <> showDefault <> value 2 <> help "Check invariant_ tests in every state reached by at most this many calls to the target contracts")

data EqOptions = EqOptions
  { codeA         ::Maybe ByteString
  , codeB         ::Maybe ByteString
  , codeAFile     ::Maybe String
  , codeBFile     ::Maybe String
  , sig           ::Maybe Text
  , arg           ::[String]
  , create        ::Bool
  }

eqOptions :: Parser EqOptions
eqOptions = EqOptions
  <$> (optional $ strOption $ long "code-a"      <> help "Bytecode of the first program")
  <*> (optional $ strOption $ long "code-b"      <> help "Bytecode of the second program")
  <*> (optional $ strOption $ long "code-a-file" <> help "First program's bytecode in a file")
  <*> (optional $ strOption $ long "code-b-file" <> help "Second program's bytecode in a file")
  <*> sigParser
  <*> argParser
  <*> createParser

data SymbolicOptions = SymbolicOptions
  { projectType       ::ProjectType
  , initialStorage    ::Maybe InitialStorage
  , getModels         ::Bool
  , showTree          ::Bool
  , showReachableTree ::Bool
  , assertions        ::Maybe String
  , sig               ::Maybe Text
  , arg               ::[String]
  , create            ::Bool
  }

symbolicOptions :: Parser SymbolicOptions
symbolicOptions = SymbolicOptions
  <$> projectTypeParser
  <*> (optional $ option auto $ long "initial-storage" <> help "Starting state for storage: Empty, Abstract (default Abstract)")
  <*> (switch $ long "get-models" <> help "Print example testcase for each execution path")
  <*> (switch $ long "show-tree" <> help "Print branches explored in tree view")
  <*> (switch $ long "show-reachable-tree" <> showDefault <> help "Print only reachable branches explored in tree view")
  <*> (optional $ strOption $ long "assertions" <> help "Comma separated list of solc panic codes to check for (default: user defined assertion violations only)")
  <*> sigParser
  <*> argParser
  <*> createParser

data ExecOptions = ExecOptions
  { projectType :: ProjectType
  , create :: Bool
  , jsonTrace :: Bool
  }
execOptions :: Parser ExecOptions
execOptions = ExecOptions
  <$> projectTypeParser
  <*> createParser
  <*> (switch $ long "json-trace" <> help "Output a geth compatible json trace")

-- Combined options data type
data Command
  = Symbolic   CommonFileOptions SymbolicOptions CommonExecOptions CommonOptions
  | Equal      EqOptions CommonOptions
  | Test       TestOptions  CommonOptions
  | Exec       CommonFileOptions ExecOptions CommonExecOptions CommonOptions
  | Version

-- Parser for the subcommands
commandParser :: Parser Command
commandParser = subparser
  ( command "test"
      (info (Test <$> testOptions <*> commonOptions <**> helper)
        (progDesc "Prove Foundry unit tests prefixed with `prove` by default"
        <> footer "For more help: https://hevm.dev/std-test-tutorial.html" ))
  <> command "equivalence"
      (info (Equal <$> eqOptions <*> commonOptions <**> helper)
        (progDesc "Prove equivalence between two programs"
        <> footer "For more help: https://hevm.dev/equivalence-checking-tutorial.html" ))
  <> command "symbolic"
      (info (Symbolic <$> commonFileOptions <*> symbolicOptions <*> commonExecOptions <*> commonOptions <**> helper)
        (progDesc "Symbolically explore an abstract program"
        <> footer "For more help, see: https://hevm.dev/symbolic-execution-tutorial.html" ))
  <> command "exec"
      (info (Exec <$> commonFileOptions <*> execOptions <*> commonExecOptions <*> commonOptions <**> helper)
        (progDesc "Concretely execute a given program"
        <> footer "For more help, see https://hevm.dev/exec.html" ))
  <> command "version"
      (info (pure Version)
        (progDesc "Show the version of the tool"))
  )

type URL = Text

deriving instance OptionsGeneric.ParseField Word256
deriving instance OptionsGeneric.ParseField [Word256]

data InitialStorage
  = Empty
  | Abstract
  deriving (Show, Read, OptionsGeneric.ParseField)

getFullVersion :: [Char]
getFullVersion = showVersion Paths.version
#ifdef GIT_INFO
  <> either (const "") formatGitInfo $$tGitInfoCwdTry
  where
    formatGitInfo gitInfo = " [git rev " <> giBranch gitInfo <> "@" <> giHash gitInfo <> "]"
#endif

main :: IO ()
main = do
  -- under a non-UTF-8 locale (e.g. LANG unset in Docker) printing a non-ASCII
  -- character would otherwise throw and abort the run
  forM_ [stdout, stderr] $ \h ->
    hGetEncoding h >>= mapM_ (\e -> hSetEncoding h =<< mkTextEncoding (show e <> "//TRANSLIT"))
  cmd <- execParser $ info (commandParser <**> helper)
    ( Options.fullDesc
    <> progDesc "hevm, a symbolic and concrete EVM bytecode execution framework"
    <> footer "See https://hevm.dev for more information"
    )

  case cmd of
    Symbolic cFileOpts symbOpts cExecOpts cOpts -> do
      env <- makeEnv cOpts
      root <- getRoot cOpts
      withCurrentDirectory root $ runEnv env $ withProgress (progressOpts env cOpts) $ serving cOpts $ symbCheck cFileOpts symbOpts cExecOpts cOpts
    Equal eqOpts cOpts -> do
      when cOpts.interactive $ do
        putStrLn "Error: --interactive is not supported for equivalence checking"
        exitFailure
      env <- makeEnv cOpts
      runEnv env $ withProgress (progressOpts env cOpts) $ serving cOpts $ equivalence eqOpts cOpts
    Test testOpts cOpts -> do
      env <- makeEnv cOpts
      root <- getRoot cOpts
      solver <- getSolver cOpts.solver
      solverCount <- liftIO $ maybe (defaultSolverCount cOpts.smtMemory) pure cOpts.numSolvers
      runEnv env $ withProgress (progressOpts env cOpts) $ serving cOpts $ withSolvers solver solverCount (Just cOpts.smtTimeout) cOpts.smtMemory $ \solvers -> do
        buildOut <- readBuildOutput root testOpts.projectType
        case buildOut of
          Left e -> liftIO $ do
            putStrLn $ "Error: " <> e
            exitFailure
          Right out -> withRpcSession cOpts testOpts.rpc testOpts.number $ \fetchSess -> do
            -- TODO: which functions here actually require a BuildOutput, and which can take it as a Maybe?
            unitTestOpts <- unitTestOptions testOpts cOpts solvers fetchSess (Just out)
            when cOpts.interactive $ do
              debugTestVm unitTestOpts out >>= \case
                Left err -> liftIO $ T.putStrLn err >> exitFailure
                Right vm -> do
                  sess <- liftIO $ setSnapshotInterval cOpts.snapshotEvery <$> newSession unitTestOpts.dapp vm
                  serveSession (Fetch.oracle solvers unitTestOpts.sess unitTestOpts.rpcInfo) cOpts.port announce sess
              liftIO exitSuccess
            res <- unitTest unitTestOpts out
            Progress.stopStatus
            liftIO $ unless (uncurry (&&) res) exitFailure
    Exec cFileOpts execOpts cExecOpts cOpts-> do
      env <- makeEnv cOpts
      runEnv env $ withProgress ((progressOpts env cOpts) { statusLine = False }) $ serving cOpts $ launchExec cFileOpts execOpts cExecOpts cOpts
    Version {} ->putStrLn getFullVersion
  where
    progressOpts :: Env -> CommonOptions -> ProgressOpts
    progressOpts env cOpts = ProgressOpts
      { logFile = env.config.progressLog
      , logExprs = env.config.progressExprs
      , statusLine = Prelude.not cOpts.noProgress && Prelude.not cOpts.debug && Prelude.not cOpts.interactive
      , track = cOpts.serve || cOpts.interactive
      }
    makeEnv :: CommonOptions -> IO Env
    makeEnv cOpts = do
      when (cOpts.maxBufSize > 64) $ do
        putStrLn "Error: maxBufSize must be less than or equal to 64. That limits buffers to a size of 2^64, which is more than enough for practical purposes"
        exitFailure
      when (cOpts.maxBufSize < 0) $ do
        putStrLn "Error: maxBufSize must be at least 0. Negative values do not make sense. A value of zero means at most 1 byte long buffers"
        exitFailure
      when (cOpts.keccakDistance < 256 || cOpts.keccakDistance > 2 ^ (64 :: Int)) $ do
        putStrLn "Error: --keccak-distance must be between 256 and 2^64"
        exitFailure
      pure Env { config = defaultConfig
        { dumpQueries = cOpts.smtDebug
        , dumpUnsolved = cOpts.dumpUnsolved
        , debug = cOpts.debug
        , dumpEndStates = cOpts.debug
        , dumpExprs = cOpts.debug
        , dumpTrace = cOpts.trace
        , decomposeStorage = Prelude.not cOpts.noDecompose
        , promiseNoReent = cOpts.promiseNoReent
        , maxBufSize = cOpts.maxBufSize
        , maxWidth = cOpts.maxWidth
        , maxMemArgSplit = cOpts.maxMemArgSplit
        , maxDepth = cOpts.maxDepth
        , verb = cOpts.verb
        , simp = Prelude.not cOpts.noSimplify
        , onlyDeployed = cOpts.onlyDeployed
        , earlyAbort = Prelude.not cOpts.noEarlyAbort
        , mergeMaxBudget = cOpts.mergeMaxBudget
        , maxDynSize = cOpts.maxDynSize
        , abstractArith = Prelude.not cOpts.noAbstractArith
        , hashConsExplore = Prelude.not cOpts.noHashCons
        , progressLog = progressFile cOpts
        , progressExprs = cOpts.progressExprs || cOpts.verb >= 4
        , checkStaticBranches = cOpts.checkStaticBranches
        , keccakDistanceAll = cOpts.keccakDistanceAll
        , keccakDistance = cOpts.keccakDistance
        , smtBranchTimeout = Just cOpts.smtBranchTimeout
        } }
    serving :: MonadUnliftIO m => CommonOptions -> m a -> m a
    serving cOpts
      | cOpts.serve && Prelude.not cOpts.interactive = withProgressServer cOpts.port $ \p ->
          putStrLn ("hevm progress at http://127.0.0.1:" <> show p <> "/progress") >> hFlush stdout
      | otherwise = id
    progressFile cOpts = case cOpts.progressLog of
      Nothing | cOpts.verb >= 3 -> Just "hevm-progress.jsonl"
      f -> f


getCode :: App m => Maybe String -> Maybe ByteString -> m (Maybe ByteString)
getCode fname code = liftIO $ do
  when (isJust fname && isJust code) $ do
    putStrLn "Error: Cannot provide both a file and code"
    exitFailure
  case fname of
    Nothing -> pure $ fmap strip code
    Just f -> do
      result <- try (BS.readFile f) :: IO (Either IOException BS.ByteString)
      case result of
        Left e -> do
          putStrLn $ "Error reading file: " <> show e
          exitFailure
        Right content -> do
          pure $ Just $ strip (BS.toStrict content)
  where
    strip = BC.filter (\c -> c /= ' ' && c /= '\n' && c /= '\r' && c /= '\t' && c /= '"')

equivalence :: App m => EqOptions -> CommonOptions -> m ()
equivalence eqOpts cOpts = do
  bytecodeA' <- getCode eqOpts.codeAFile eqOpts.codeA
  bytecodeB' <- getCode eqOpts.codeBFile eqOpts.codeB
  let bytecodeA = decipher bytecodeA'
  let bytecodeB = decipher bytecodeB'
  when (isNothing bytecodeA) $ liftIO $ do
    putStrLn "Error: invalid or no bytecode for program A. Provide a valid one with --code-a or --code-a-file"
    exitFailure
  when (isNothing bytecodeB) $ liftIO $ do
    putStrLn "Error: invalid or no bytecode for program B. Provide a valid one with --code-b or --code-b-file"
    exitFailure
  let veriOpts = (defaultVeriOpts :: VeriOpts) { iterConf = IterConfig {
                            maxIter = parseMaxIters cOpts.maxIterations
                            , maxConcreteIter = parseMaxIters cOpts.maxConcreteIterations
                            , askSmtIters = cOpts.askSmtIterations
                            , loopHeuristic = cOpts.loopDetectionHeuristic
                            }
                          }
  (calldata, _caveats) <- buildCalldata cOpts eqOpts.sig eqOpts.arg
  solver <- liftIO $ getSolver cOpts.solver
  solverCount <- liftIO $ maybe (defaultSolverCount cOpts.smtMemory) pure cOpts.numSolvers
  withSolvers solver solverCount (Just cOpts.smtTimeout) cOpts.smtMemory $ \s -> do
    eq <- equivalenceCheck s Nothing (fromJust bytecodeA) (fromJust bytecodeB) veriOpts calldata eqOpts.create
    let anyIssues =  not (null eq.partials) || any (isUnknown . fst) eq.res  || any (isError . fst) eq.res
        cd = fst calldata
    cexes <- replayEqCexes s eqOpts.create (fromJust bytecodeA) (fromJust bytecodeB) cd (mapMaybe getCexP eq.res)
    let nValidated = length [() | (_, _, Validated {}) <- cexes]
    Progress.markPhase "report" [("cexes", length cexes), ("validated", nValidated), ("partials", length eq.partials)]
    Progress.stopStatus
    liftIO $ case (nValidated > 0, null cexes && Prelude.not anyIssues) of
      (True, _) -> putStrLn "   \x1b[31m[FAIL]\x1b[0m Contracts do not behave equivalently"
      (_, True) -> putStrLn "   \x1b[32m[PASS]\x1b[0m Contracts behave equivalently"
      _         -> putStrLn "   \x1b[31m[FAIL]\x1b[0m Contracts may not behave equivalently"
    liftIO $ printWarnings Progress.printOut Nothing mempty eq.partials (map fst eq.res) "the contracts under test"
    case cexes of
      [] -> liftIO $ do
        when anyIssues exitFailure
        putStrLn "No discrepancies found"
      _ -> liftIO $ do
        T.putStr . T.unlines $ cexHeader (length cexes) nValidated : concatMap (\c -> ["-----", formatCexes cd c]) cexes
        exitFailure
  where
    decipher = maybe Nothing (hexByteString . strip0x)
    getCexP :: (ProofResult a b, String) -> Maybe (a, String)
    getCexP (Cex c, reason) = Just (c, reason)
    getCexP _ = Nothing
    cexHeader :: Int -> Int -> Text
    cexHeader 1 1 = "Not equivalent. This input results in differing behaviours:"
    cexHeader _ v | v > 0 = "Not equivalent. These inputs result in differing behaviours:"
    cexHeader 1 _ = "Possibly not equivalent: the input below could not be confirmed by running A and B concretely:"
    cexHeader n _ = "Possibly not equivalent: none of these " <> T.pack (show n) <> " inputs could be confirmed by running A and B concretely:"
    bold t = "\x1b[1m" <> t <> "\x1b[0m"
    formatCexes cd (cex, reason, replay) = formatCex cd Nothing cex <> bold "Difference:" <> " " <> T.pack reason
      <> "\n" <> bold "Concrete replay:" <> " " <> replayTagColoured replay <> case replay of
        Validated a b -> "\n  A: " <> a <> "\n  B: " <> b
        NotReproducible a b -> "\n  A: " <> a <> "\n  B: " <> b
        CannotReplay _ -> ""
    -- as `hevm test` shows its counterexamples
    replayTagColoured r = case r of
      Validated {} -> "\x1b[90m[" <> replayTag r <> "]\x1b[0m"
      NotReproducible {} -> "\x1b[31m[" <> replayTag r <> "]\x1b[0m"
      CannotReplay _ -> "\x1b[33m[" <> replayTag r <> "]\x1b[0m"

getSolver :: Text -> IO Solver
getSolver s = case T.unpack s of
  "z3" -> onPath "z3" Z3
  "cvc5" -> onPath "cvc5" CVC5
  "bitwuzla" -> onPath "bitwuzla" Bitwuzla
  "empty" -> pure EmptySolver
  input -> do
    putStrLn $ "unrecognised solver: " <> input
    exitFailure
  where
    onPath name solver = findExecutable name >>= \case
      Just _ -> pure solver
      Nothing -> do
        putStrLn $ "Error: the SMT solver " <> name <> " is not installed (not found in PATH). "
          <> "Install it, or pick another one with --solver (bitwuzla, z3, or cvc5)."
        exitFailure

getSrcInfo :: App m => ProjectType -> CommonOptions -> m DappInfo
getSrcInfo projectType cOpts = do
  root <- liftIO $ getRoot cOpts
  conf <- readConfig
  liftIO $ withCurrentDirectory root $ do
    outExists <- doesDirectoryExist (root System.FilePath.</> "out")
    if outExists
    then do
      buildOutput <- runEnv Env {config = conf} $ readBuildOutput root projectType
      case buildOutput of
        Left _ -> pure emptyDapp
        Right o -> pure $ dappInfo root o
    else pure emptyDapp

getRoot :: CommonOptions -> IO FilePath
getRoot cmd = maybe getCurrentDirectory makeAbsolute cmd.root

parseMaxIters :: Integer -> Maybe Integer
parseMaxIters num = if num < 0 then Nothing else Just num

-- | Builds a buffer representing calldata based on the given cli arguments,
-- together with any program-wide soundness caveats incurred (see 'Caveat').
buildCalldata :: App m => CommonOptions -> Maybe Text -> [String] -> m ((Expr Buf, [Prop]), [Caveat])
buildCalldata cOpts sig arg = case (cOpts.calldata, sig) of
  -- fully abstract calldata
  (Nothing, Nothing) -> mkCalldata Nothing []
  -- fully concrete calldata
  (Just c, Nothing) -> do
    let val = hexByteString $ strip0x c
    if (isNothing val) then liftIO $ do
      putStrLn $ "Error, invalid calldata: " <>  show c
      exitFailure
    else pure ((ConcreteBuf (fromJust val), []), [])
  -- calldata according to given abi with possible specializations from the `arg` list
  (Nothing, Just sig') -> do
    method' <- liftIO $ functionAbi sig'
    mkCalldata (Just (Sig method'.methodSignature (snd <$> method'.inputs))) arg
  -- both args provided
  (_, _) -> liftIO $ do
    putStrLn "incompatible options provided: --calldata and --sig"
    exitFailure


-- If function signatures are known, they should always be given for best results.
symbCheck :: App m => CommonFileOptions -> SymbolicOptions -> CommonExecOptions -> CommonOptions -> m ()
symbCheck cFileOpts sOpts cExecOpts cOpts = withRpcSession cOpts cExecOpts.rpc cExecOpts.block $ \sess -> do
  let block' = maybe Fetch.Latest Fetch.BlockNumber cExecOpts.block
      blockUrlInfo = (,) block' <$> cExecOpts.rpc
  (calldata, caveats) <- buildCalldata cOpts sOpts.sig sOpts.arg
  preState <- symvmFromCommand cExecOpts sOpts cFileOpts sess calldata
  errCodes <- case sOpts.assertions of
    Nothing -> pure defaultPanicCodes
    Just s -> case (mapM readMaybe $ splitOn "," s) of
      Nothing -> liftIO $ do
        putStrLn $ "Error: invalid assertion codes: " <> s
        exitFailure
      Just codes -> pure codes
  when (cOpts.verb > 0) $ liftIO $ putStrLn $ "Using assertion code(s): " <> intercalate "," (map show errCodes)
  solverCount <- liftIO $ maybe (defaultSolverCount cOpts.smtMemory) pure cOpts.numSolvers
  solver <- liftIO $ getSolver cOpts.solver
  withSolvers solver solverCount (Just cOpts.smtTimeout) cOpts.smtMemory $ \solvers -> do
    let veriOpts = VeriOpts { iterConf = IterConfig {
                              maxIter = parseMaxIters cOpts.maxIterations
                              , maxConcreteIter = parseMaxIters cOpts.maxConcreteIterations
                              , askSmtIters = cOpts.askSmtIterations
                              , loopHeuristic = cOpts.loopDetectionHeuristic
                              }
                            , rpcInfo = Fetch.RpcInfo blockUrlInfo
                            }
    let fetcher = Fetch.oracle solvers sess veriOpts.rpcInfo
    when cOpts.interactive $ do
      dapp <- getSrcInfo sOpts.projectType cOpts
      dsess <- liftIO $ setSnapshotInterval cOpts.snapshotEvery <$> newSession dapp preState
      serveSession fetcher cOpts.port announce dsess
      liftIO exitSuccess
    (expr, res) <- verify solvers fetcher veriOpts preState (checkAssertions errCodes) Nothing
    Progress.stopStatus
    case res of
      [] | any Expr.isPartial expr -> do
        liftIO $ putStrLn "\nNo reachable property violations discovered on the explored paths, but exploration was partial\n"
        liftIO $ printWarnings Progress.printOut Nothing mempty expr res "symbolically"
        liftIO $ printCaveats Progress.printOut caveats
        showExtras solvers sOpts calldata expr
        liftIO exitFailure
      [] -> do
        liftIO $ putStrLn "\nQED: No reachable property violations discovered\n"
        liftIO $ printCaveats Progress.printOut caveats
        showExtras solvers sOpts calldata expr
      _ -> do
        let cexs = mapMaybe getCex res
        replays <- forM cexs $ \(leaf, cex) ->
          replaySymCex (Fetch.concreteOracle sess veriOpts.rpcInfo) (checkAssertions errCodes) preState leaf cex
        let counterexamples
              | null cexs = []
              | otherwise =
                 [ ""
                 , ("Discovered the following " <> (T.pack $ show (length cexs)) <> " counterexample(s):")
                 , ""
                 ] <> zipWith (\(_, cex) r -> formatCex (fst calldata) Nothing cex <> "\x1b[1mConcrete replay:\x1b[0m " <> replayText r <> "\n") cexs replays
            -- as `hevm test` shows its counterexamples
            replayText = \case
              Right True -> "\x1b[90m[validated]\x1b[0m"
              Right False -> "\x1b[31m[not reproducible]\x1b[0m"
              Left why -> "\x1b[33m[cannot replay: " <> why <> "]\x1b[0m"
        liftIO $ T.putStrLn $ T.unlines counterexamples
        liftIO $ printWarnings Progress.printOut Nothing mempty expr res "symbolically"
        liftIO $ printCaveats Progress.printOut caveats
        showExtras solvers sOpts calldata expr
        liftIO exitFailure

showExtras :: App m => SolverGroup ->SymbolicOptions -> (Expr Buf, [Prop]) -> [Expr End] -> m ()
showExtras solvers sOpts calldata expr = do
  when sOpts.showTree $ liftIO $ do
    putStrLn "=== Leafs ===\n"
    printLeafs $ map (formatExpr . Expr.simplify) expr
    putStrLn ""
  when sOpts.showReachableTree $ do
    reached <- reachable solvers expr
    liftIO $ do
      putStrLn "=== Potentially Reachable Leafs ===\n"
      printLeafs $ map (formatExpr . Expr.simplify) reached
      putStrLn ""
  when sOpts.getModels $ do
    liftIO $ putStrLn $ "=== Models for " <> show (length expr) <> " branches ==="
    ms <- produceModels solvers expr
    liftIO $ forM_ ms (showModel (fst calldata))
  where
    printLeafs leafs =
      T.putStrLn $ indent 2 $ T.unlines $ zipWith (\i r -> "Leaf " <> T.pack (show (i :: Integer)) <> ":\n" <> r) [0..] leafs

isTestOrLib :: Text -> Bool
isTestOrLib file = T.isSuffixOf ".t.sol" file || areAnyPrefixOf ["src/test/", "src/tests/", "lib/"] file

areAnyPrefixOf :: [Text] -> Text -> Bool
areAnyPrefixOf prefixes t = any (flip T.isPrefixOf t) prefixes

launchExec :: App m => CommonFileOptions -> ExecOptions -> CommonExecOptions -> CommonOptions -> m ()
launchExec cFileOpts execOpts cExecOpts cOpts = withRpcSession cOpts cExecOpts.rpc cExecOpts.block $ \sess -> do
  dapp <- getSrcInfo execOpts.projectType cOpts
  vm <- vmFromCommand cOpts cExecOpts cFileOpts execOpts sess
  let
    block = maybe Fetch.Latest Fetch.BlockNumber cExecOpts.block
    blockUrlInfo = (,) block <$> cExecOpts.rpc
    rpcDat :: Fetch.RpcInfo = Fetch.RpcInfo blockUrlInfo

  let fetcher = Fetch.concreteOracle sess rpcDat
  when cOpts.interactive $ do
    dsess <- liftIO $ setSnapshotInterval cOpts.snapshotEvery <$> newSession dapp vm
    serveSession fetcher cOpts.port announce dsess
    liftIO exitSuccess
  vm' <- if execOpts.jsonTrace
         then do
           (vm', (_, traces)) <- runStateT (interpretWithTrace fetcher EVM.Stepper.runFully) (vm, [])
           liftIO $ do
             let ret = case vm'.result of
                         Just (VMSuccess (ConcreteBuf r)) -> ByteStringS r
                         Just (VMFailure (Revert (ConcreteBuf r))) -> ByteStringS r
                         _ -> ByteStringS ""
             let res = VMTraceStepResult ret (vm.state.gas - vm'.state.gas)
             let jsonl = toLazyByteString $ jsonlBuilder traces <> jsonLine res
             let file = "hevm-trace.jsonl"
             BS.writeFile file jsonl
             putStrLn $ "Wrote json trace to " <> show file
           pure vm'
         else EVM.Stepper.interpret fetcher vm EVM.Stepper.runFully
  writeTraceDapp dapp vm'
  case vm'.result of
    Just (VMFailure (Revert msg)) -> liftIO $ do
      let res = case msg of
                  ConcreteBuf bs -> bs
                  _ -> "<symbolic>"
      putStrLn $ "Revert: " <> (show $ ByteStringS res)
      exitWith (ExitFailure 2)
    Just (VMFailure err) -> liftIO $ do
      putStrLn $ "Error: " <> show err
      exitWith (ExitFailure 2)
    Just (VMSuccess buf) -> liftIO $ do
      let msg = case buf of
            ConcreteBuf msg' -> msg'
            _ -> "<symbolic>"
      print $ "Return: " <> (show $ ByteStringS msg)
    _ ->
      internalError "no EVM result"

-- | Creates a (concrete) VM from command line options
vmFromCommand :: App m => CommonOptions -> CommonExecOptions -> CommonFileOptions -> ExecOptions -> Maybe Fetch.Session -> m (VM Concrete)
vmFromCommand cOpts cExecOpts cFileOpts execOpts preSess = do
  let sess = fromMaybe (internalError "vmFromCommand: RPC configured without a session") preSess
  conf <- readConfig
  checkBlobCreation cExecOpts execOpts.create
  (miner,ts,baseFee,blobFee,blockNum,prevRan,slot) <- case cExecOpts.rpc of
    Nothing -> pure (LitAddr 0,Lit 0,Lit 0,Lit 1,Lit 0,Lit 0,Lit 0)
    Just url -> liftIO $ Fetch.fetchBlockWithSession conf sess block url >>= \case
      Nothing -> do
        putStrLn $ "Error, Could not fetch block" <> show block <> " from URL: " <> show url
        exitFailure
      Just Block{..} -> pure ( coinbase
                             , timestamp
                             , baseFee
                             , blobBaseFee
                             , number
                             , prevRandao
                             , fromMaybe (Lit 0) slotNumber
                             )

  codeWrapped <- getCode cFileOpts.codeFile cFileOpts.code
  contract <- case (cExecOpts.rpc, cExecOpts.address, codeWrapped) of
    (Just url, Just addr', Just c) -> liftIO $ do
      let code = hexByteString $ strip0x c
      if isNothing code then do
        putStrLn $ "Error, invalid code: " <> show c
        exitFailure
      else
        Fetch.fetchContractWithSession conf sess block url addr' >>= \case
          Fetch.FetchFailure _ -> do
            putStrLn $ "Error: contract not found: " <> show address
            exitFailure
          Fetch.FetchError e -> do
            putStrLn $ "Error: RPC failure: " <> show e
            exitFailure
          Fetch.FetchSuccess rpcContract _ ->
            -- if both code and url is given,
            -- fetch the contract and overwrite the code
              pure $ initialContract (mkCode $ fromJust code)
                & set #balance  (Lit rpcContract.balance)
                & set #nonce    (Just rpcContract.nonce)

    (Just url, Just addr', Nothing) ->
      liftIO $ Fetch.fetchContractWithSession conf sess block url addr' >>= \case
        Fetch.FetchFailure _ -> do
          putStrLn $ "Error, contract not found: " <> show address
          exitFailure
        Fetch.FetchError e -> do
          putStrLn $ "Error: RPC failure: " <> show e
          exitFailure
        Fetch.FetchSuccess rpcContract _ -> pure $ Fetch.makeContractFromRPC rpcContract

    (_, _, Just c)  -> do
      let code = hexByteString $ strip0x c
      if (isNothing code) then liftIO $ do
        putStrLn $ "Error, invalid code: " <> show c
        exitFailure
      else pure $ initialContract (mkCode $ fromJust code)

    (_, _, Nothing) -> liftIO $ do
      putStrLn "Error, must provide at least (rpc + address) or code"
      exitFailure

  checkInitCode cExecOpts contract
  let ts' = case maybeLitWordSimp ts of
        Just t -> t
        Nothing -> internalError "unexpected symbolic timestamp when executing vm test"

  if (isNothing bsCallData) then liftIO $ do
    putStrLn $ "Error, invalid calldata: " <> show calldata
    exitFailure
  else liftIO $ do
    vm <- stToIO $ vm0 baseFee blobFee miner ts' blockNum prevRan slot contract
    pure $ EVM.Transaction.initTx vm
  where
        bsCallData = bytes (.calldata) (pure "")
        block   = maybe Fetch.Latest Fetch.BlockNumber cExecOpts.block
        val     = word (.value) 0
        caller  = addr (.caller) (LitAddr 0)
        origin  = addr (.origin) (LitAddr 0)
        calldata = ConcreteBuf $ fromJust bsCallData
        decipher = hexByteString . strip0x
        mkCode bs = if execOpts.create
                    then InitCode bs mempty
                    else RuntimeCode (ConcreteRuntimeCode bs)
        address = if execOpts.create
                  then addr (.address) (Concrete.createAddress (fromJust $ maybeLitAddrSimp origin) (W64 $ word64 (.nonce) 0))
                  else addr (.address) (LitAddr 0xacab)

        vm0 baseFee blobFee miner ts blockNum prevRan slot c = makeVm $ (defaultVMOpts @Concrete)
          { contract       = c
          , calldata       = (calldata, [])
          , value          = Lit val
          , address        = address
          , caller         = caller
          , origin         = origin
          , gas            = word64 (.gas) 0xffffffffffffffff
          , baseFee        = maybe baseFee Lit cExecOpts.basefee
          , blobBaseFee    = maybe blobFee Lit cExecOpts.blobbasefee
          , txBlobHashes   = Just (fromMaybe [] cExecOpts.blobHashes)
          , priorityFee    = word (.priorityFee) 0
          , gaslimit       = word64 (.gaslimit) 0xffffffffffffffff
          , coinbase       = addr (.coinbase) miner
          , number         = maybe blockNum Lit cExecOpts.number
          , timestamp      = Lit $ word (.timestamp) ts
          , slotNumber     = maybe slot Lit cExecOpts.slotNumber
          , blockGaslimit  = word64 (.gaslimit) 0xffffffffffffffff
          , gasprice       = word (.gasprice) 0
          , maxCodeSize    = word (.maxcodesize) amsterdamCodeSize
          , prevRandao     = maybe prevRan Lit cExecOpts.prevRandao
          , chainId        = word (.chainid) 1
          , create         = (.create) execOpts
          }
        word f def = fromMaybe def (f cExecOpts)
        word64 f def = fromMaybe def (f cExecOpts)
        addr f def = maybe def LitAddr (f cExecOpts)
        bytes f def = maybe def decipher (f cOpts)

symvmFromCommand :: App m =>
  CommonExecOptions -> SymbolicOptions -> CommonFileOptions -> Maybe Fetch.Session ->
  (Expr Buf, [Prop]) -> m (VM EVM.Types.Symbolic)
symvmFromCommand cExecOpts sOpts cFileOpts preSess calldata = do
  let sess = fromMaybe (internalError "symvmFromCommand: RPC configured without a session") preSess
  conf <- readConfig
  checkBlobCreation cExecOpts sOpts.create
  (miner,blockNum,baseFee,blobFee,prevRan,slot) <- case cExecOpts.rpc of
    Nothing -> pure (SymAddr "miner",BlockNumber,BaseFee,BlobBaseFee,PrevRandao,SlotNumber)
    Just url -> liftIO $ Fetch.fetchBlockWithSession conf sess block url >>= \case
      Nothing -> do
        putStrLn $ "Error, Could not fetch block" <> show block <> " from URL: " <> show url
        exitFailure
      Just Block{..} -> pure ( coinbase
                             , number
                             , baseFee
                             , blobBaseFee
                             , prevRandao
                             , fromMaybe SlotNumber slotNumber
                             )

  let
    caller = maybe (SymAddr "caller") LitAddr cExecOpts.caller
    ts = maybe Timestamp Lit cExecOpts.timestamp
    callvalue = maybe TxValue Lit cExecOpts.value
    storageBase = maybe AbstractBase parseInitialStorage (sOpts.initialStorage)

  codeWrapped <- getCode cFileOpts.codeFile cFileOpts.code
  contract <- case (cExecOpts.rpc, cExecOpts.address, codeWrapped) of
    (Just url, Just addr', _) ->
      liftIO $ Fetch.fetchContractWithSession conf sess block url addr' >>= \case
        Fetch.FetchFailure _ -> do
          putStrLn "Error, contract not found."
          exitFailure
        Fetch.FetchError e -> do
          putStrLn $ "Error: RPC failure: " <> show e
          exitFailure
        Fetch.FetchSuccess rpcContract' _ -> case codeWrapped of
              Nothing -> pure $ Fetch.makeContractFromRPC rpcContract'
              -- if both code and url is given,
              -- fetch the contract and overwrite the code
              Just c -> do
                let c' = decipher c
                if isNothing c' then do
                  putStrLn $ "Error, invalid code: " <> show c
                  exitFailure
                else pure $ do
                  initialContract (mkCode $ fromJust c')
                        & set #balance (Lit rpcContract'.balance)
                        & set #nonce (Just rpcContract'.nonce)

    (_, _, Just c) -> liftIO $ do
      let c' = decipher c
      if isNothing c' then do
        putStrLn $ "Error, invalid code: " <> show c
        exitFailure
      else case storageBase of
        EmptyBase -> pure (initialContract . mkCode $ fromJust c')
        AbstractBase -> pure ((`abstractContract` address) . mkCode $ fromJust c')

    (_, _, Nothing) -> liftIO $ do
      putStrLn "Error, must provide at least (rpc + address) or code"
      exitFailure

  checkInitCode cExecOpts contract
  vm <- liftIO $ stToIO $ vm0 baseFee blobFee miner ts blockNum prevRan slot calldata callvalue caller contract storageBase
  pure $ EVM.Transaction.initTx vm

  where
    decipher = hexByteString . strip0x
    block = maybe Fetch.Latest Fetch.BlockNumber cExecOpts.block
    origin = eaddr (.origin) (SymAddr "origin")
    mkCode bs = if sOpts.create
                   then InitCode bs mempty
                   else RuntimeCode (ConcreteRuntimeCode bs)
    address = eaddr (.address) (SymAddr "entrypoint")
    originAddr = eaddr (.origin) (SymAddr "origin")
    originContr = abstractContract (RuntimeCode (SymbolicRuntimeCode mempty)) originAddr
    vm0 baseFee blobFee miner ts blockNum prevRan slot cd callvalue caller c baseState = makeVm $ defaultVMOpts
      { contract       = c
      , otherContracts = [(originAddr, originContr)]
      , calldata       = cd
      , value          = callvalue
      , address        = address
      , caller         = caller
      , origin         = origin
      , gaslimit       = word64 (.gaslimit) 0xffffffffffffffff
      , baseFee        = maybe baseFee Lit cExecOpts.basefee
      , blobBaseFee    = maybe blobFee Lit cExecOpts.blobbasefee
      , txBlobHashes   = if sOpts.create then Just [] else cExecOpts.blobHashes
      , priorityFee    = word (.priorityFee) 0
      , coinbase       = eaddr (.coinbase) miner
      , number         = maybe blockNum Lit cExecOpts.number
      , timestamp      = ts
      , slotNumber     = maybe slot Lit cExecOpts.slotNumber
      , blockGaslimit  = word64 (.gaslimit) 0xffffffffffffffff
      , gasprice       = word (.gasprice) 0
      , maxCodeSize    = word (.maxcodesize) amsterdamCodeSize
      , prevRandao     = maybe prevRan Lit cExecOpts.prevRandao
      , chainId        = word (.chainid) 1
      , create         = (.create) sOpts
      , baseState      = baseState
      }
    word f def = fromMaybe def (f cExecOpts)
    word64 f def = fromMaybe def (f cExecOpts)
    eaddr f def = maybe def LitAddr (f cExecOpts)

withRpcSession :: App m => CommonOptions -> Maybe URL -> Maybe W256 -> (Maybe Fetch.Session -> m a) -> m a
withRpcSession _ Nothing _ act = act Nothing
withRpcSession cOpts url@(Just _) block act = do
  loc <- case cOpts.cacheDir of
    Just d -> pure $ Just (Fetch.CacheDir d)
    Nothing | cOpts.noRpcCache -> pure Nothing
            | otherwise -> liftIO $ Just . Fetch.PerChainUnder <$> getXdgDirectory XdgCache ("hevm" </> "rpc")
  Fetch.withCachedSession loc url block (act . Just)

unitTestOptions :: App m => TestOptions -> CommonOptions -> SolverGroup -> Maybe Fetch.Session -> Maybe BuildOutput -> m (UnitTestOptions)
unitTestOptions testOpts cOpts solvers sess buildOutput = do
  root <- liftIO $ getRoot cOpts
  internalReverts <- if testOpts.projectType == Foundry && not testOpts.allowInternalExpectRevert
    then liftIO $ foundryAllowsInternalExpectRevert root
    else pure testOpts.allowInternalExpectRevert

  let srcInfo = maybe emptyDapp (dappInfo root) buildOutput
  let blockUrlInfo = case (testOpts.number, testOpts.rpc) of
          (Just block, Just url) -> Just (Fetch.BlockNumber block, url)
          (Nothing, Just url) -> Just (Fetch.Latest, url)
          _ -> Nothing
      rpcDat = Fetch.RpcInfo blockUrlInfo
  params <- paramsFromRpc rpcDat sess
  let testn = params.number
      block' = if 0 == testn
       then Fetch.Latest
       else Fetch.BlockNumber testn
  pure UnitTestOptions
    { solvers = solvers
    , sess = sess
    , rpcInfo = let i = case testOpts.rpc of
                     Just url -> Just (block', url)
                     Nothing  -> Nothing
                in rpcDat { Fetch.blockNumURL = i }
    , maxIter = parseMaxIters cOpts.maxIterations
    , maxConcreteIter = parseMaxIters cOpts.maxConcreteIterations
    , askSmtIters = cOpts.askSmtIterations
    , smtTimeout = Just cOpts.smtTimeout
    , methodFilter = \(TestMethodInfo _ (Sig name _)) -> (testOpts.prefix `T.isPrefixOf` name || "invariant_" `T.isPrefixOf` name)
        && maybe True (\match -> regexMatches match name) testOpts.match
    , testParams = params { slotNumber = testOpts.slotNumber <|> params.slotNumber }
    , dapp = srcInfo
    , ffiAllowed = testOpts.ffi
    , allowInternalExpectRevert = internalReverts
    , checkFailBit = True
    , loopHeuristic = cOpts.loopDetectionHeuristic
    , printOut = Progress.printOut
    , invariantDepth = testOpts.invariantDepth
    }
parseInitialStorage :: InitialStorage -> BaseState
parseInitialStorage Empty = EmptyBase
parseInitialStorage Abstract = AbstractBase

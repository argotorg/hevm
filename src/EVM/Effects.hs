{-|
Module      : Effects
Description : Domain specific effects

This module contains custom app specific mtl style effects for hevm
These are written in the style of the ReaderT over IO pattern [1].
Right now we only have a single `ReadConfig` effect, but over time hope to
migrate most usages of IO into custom effects here.

This framework would allow us to have multiple interpretations for effects
(e.g. a pure version for tests), but for now we interpret everything in IO
only.

[1]: https://www.fpcomplete.com/blog/readert-design-pattern/
-}

module EVM.Effects where

import Control.Monad.Reader
import Control.Monad.IO.Unlift
import Data.IORef (IORef, newIORef, readIORef, atomicModifyIORef')
import Data.IntSet (IntSet)
import Data.IntSet qualified as IntSet
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import EVM.Types (Expr, EType(EWord))
import Data.Text (Text)
import Data.Text.IO qualified as T
import Numeric.Natural (Natural)
import System.IO (stderr)


-- Abstract Effects --------------------------------------------------------------------------------
-- Here we define the abstract interface for the effects that we wish to model


-- Read from global config
class Monad m => ReadConfig m where
  readConfig ::  m Config

-- | Solidity uses separate instruction-indexed source maps for these phases.
data CoveragePhase = CreationCoverage | RuntimeCoverage deriving (Eq, Ord, Show)

-- | Distinct dispatched instruction indices by code phase and executing code hash.
-- A handle can be shared across forks and successive symbolic transactions.
newtype SymbolicCoverage = SymbolicCoverage (IORef (Map (CoveragePhase, Expr EWord) IntSet))
  deriving (Eq)

instance Show SymbolicCoverage where
  show _ = "<symbolic coverage>"

newSymbolicCoverage :: IO SymbolicCoverage
newSymbolicCoverage = SymbolicCoverage <$> newIORef mempty

readSymbolicCoverage :: SymbolicCoverage -> IO (Map (CoveragePhase, Expr EWord) IntSet)
readSymbolicCoverage (SymbolicCoverage ref) = readIORef ref

recordSymbolicInstruction :: SymbolicCoverage -> CoveragePhase -> Expr EWord -> Int -> IO ()
recordSymbolicInstruction (SymbolicCoverage ref) phase hash ix =
  atomicModifyIORef' ref $ \covered ->
    (Map.insertWith IntSet.union (phase, hash) (IntSet.singleton ix) covered, ())

data Config = Config
  { symbolicCoverage :: Maybe SymbolicCoverage
  , dumpQueries      :: Bool
  , dumpExprs        :: Bool
  , dumpEndStates    :: Bool
  , dumpUnsolved     :: Maybe FilePath
  , debug            :: Bool
  , dumpTrace        :: Bool
  , decomposeStorage :: Bool
  , promiseNoReent   :: Bool
  , maxBufSize       :: Int
  , maxWidth         :: Int
  -- | at most this many values of a subterm a memory offset or size depends on are explored one by one
  , maxMemArgSplit   :: Int
  , maxDepth         :: Maybe Int
  , verb             :: Int
  , simp             :: Bool
  , onlyDeployed     :: Bool
  , earlyAbort       :: Bool
  , mergeMaxBudget   :: Int        -- ^ Max instructions for speculative merge exploration
  , maxDynSize       :: Int        -- ^ Max byte length for concretized dynamic types (bytes, string)
  , abstractArith    :: Bool
  , hashConsExplore  :: Bool       -- ^ Share equal subterms (EVM.HashCons)
  , progressLog      :: Maybe FilePath
  , progressExprs    :: Bool
  -- | Internal check: ask the solver to confirm every branch side that
  -- exploration drops by simplification alone
  , checkStaticBranches :: Bool
  -- | Timeout in seconds for the queries that decide which branches to explore, capped by the
  -- solver timeout. A branch the solver cannot decide is explored on both sides.
  , smtBranchTimeout :: Maybe Natural
  }
  deriving (Show, Eq)

defaultConfig :: Config
defaultConfig = Config
  { symbolicCoverage = Nothing
  , dumpQueries = False
  , dumpExprs = False
  , dumpEndStates = False
  , dumpUnsolved = Nothing
  , debug = False
  , dumpTrace = False
  , decomposeStorage = True
  , promiseNoReent = False
  , maxBufSize = 24
  , maxWidth = 100
  , maxMemArgSplit = 8
  , maxDepth = Nothing
  , verb = 0
  , simp = True
  , onlyDeployed = False
  , earlyAbort = False
  , mergeMaxBudget = 100
  , maxDynSize = 64
  , abstractArith = True
  , hashConsExplore = True
  , progressLog = Nothing
  , progressExprs = False
  , checkStaticBranches = False
  , smtBranchTimeout = Just 20
  }

-- Write to the console
class Monad m => TTY m where
  writeOutput :: Text -> m ()
  writeErr :: Text -> m ()

-- IO Interpretation -------------------------------------------------------------------------------


newtype Env = Env
  { config :: Config
  }

defaultEnv :: Env
defaultEnv = Env { config = defaultConfig }

instance Monad m => ReadConfig (ReaderT Env m) where
  readConfig = do
    e <- ask
    pure e.config

instance (Monad m, MonadIO m) => TTY (ReaderT Env m) where
  writeOutput txt = liftIO $ T.putStrLn txt
  writeErr txt = liftIO $ T.hPutStr stderr txt

runEnv :: Env -> ReaderT Env m a -> m a
runEnv e a = runReaderT a e


-- Helpful Aliases ---------------------------------------------------------------------------------


type App m = (MonadUnliftIO m, ReadConfig m, TTY m)

runApp :: ReaderT Env m a -> m a
runApp = runEnv defaultEnv

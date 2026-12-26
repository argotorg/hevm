-- | Bounded invariant exploration independent of a test framework. Clients
-- select targets and supply the semantics of their checks. Reaching the depth
-- limit is a bounded search result, not an inductive invariant proof.
module EVM.Invariant.Driver
  ( Exploration
  , ExplorationConfig(..)
  , newExploration
  , newExplorationWithProgress
  , ExplorationEvent(..)
  , CallProgress(..)
  , explorationStatus
  , exploreLevel
  , Check(..)
  , Counterexample(..)
  , CheckResult(..)
  , checkInvariant
  , searchInvariant
  , ConcreteCall(..)
  , concretizeCalls
  , concreteAddr
  , replayCall
  , replayCalls
  ) where

import Control.Monad (foldM, forM, when)
import Control.Monad.IO.Class (MonadIO, liftIO)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT, get)
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.Aeson.Types (Pair)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.IORef (IORef, newIORef, readIORef, modifyIORef')
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import Optics.Core

import EVM.ABI (AbiValue, AbiVals(..), Sig(..), callSig, decodeBuf)
import EVM.Effects
import EVM.Expr qualified as Expr
import EVM.Fetch (Fetcher)
import EVM.Invariant
import EVM.Progress qualified as Progress
import EVM.Solvers (SolverGroup)
import EVM.Stepper qualified as Stepper
import EVM.SymExec (IterConfig, Postcondition, VeriOpts(..), groupPartials, verify)
import EVM.SymExec.Cex (calldataFromCex, subModel)
import EVM.Types

data ExplorationConfig = ExplorationConfig
  { targets :: [Target]
  , senders :: Senders
  , callConfig :: CallConfig
  -- | Checked on every completed call, including successful calls and calls
  -- whose successor is pruned. Clients define which return values, storage
  -- changes or execution failures violate their assertion semantics.
  , postcondition :: Postcondition
  -- | Skip states whose 'stateKey' was reached before.
  , pruneStates :: Bool
  }

-- | A single-threaded cache shared by all checks from the same initial state.
-- Solver settings and fetcher must stay the same throughout its lifetime.
data Exploration = Exploration
  { options :: ExplorationConfig
  , levels :: IORef [[InvState]]
  , visited :: Maybe (IORef (Set StateKey))
  , outcomes :: IORef Transition
  , progress :: ExplorationEvent -> IO ()
  }

-- | Events for a client's progress callback. Positions are within the current
-- frontier; later depths can have more states. Prefixes hold Nothing for waits.
data ExplorationEvent
  = ExploringCall
      { depth :: Int
      , stateIndex :: Int
      , stateCount :: Int
      , prefix :: [Maybe Target]
      , currentCall :: CallProgress
      }
  | LevelFinished
      { depth :: Int
      , reachedStates :: Int
      , partialCount :: Int
      , issueCount :: Int
      , probeCount :: Int
      }
  | CheckingInvariant
      { depth :: Int
      , stateIndex :: Int
      , stateCount :: Int
      , prefix :: [Maybe Target]
      , checkTarget :: Target
      }

newExploration :: MonadIO m => ExplorationConfig -> VM Symbolic -> m Exploration
newExploration options = newExplorationWithProgress options (const $ pure ())

newExplorationWithProgress :: MonadIO m
  => ExplorationConfig -> (ExplorationEvent -> IO ()) -> VM Symbolic -> m Exploration
newExplorationWithProgress options progress vm = liftIO $ do
  levels <- newIORef [[InvState vm []]]
  visited <- if options.pruneStates
    then Just <$> newIORef (Set.singleton $ stateKey vm) else pure Nothing
  outcomes <- newIORef mempty
  pure Exploration { options, levels, visited, outcomes, progress }

callTargets :: InvState -> [Maybe Target]
callTargets st = map (\case Call{target} -> Just target; NoCall{} -> Nothing) st.calls

targetFields :: Target -> [Pair]
targetFields target =
  [ "contract" .= target.contractName
  , "target" .= T.pack (show target.addr)
  , "function" .= callSig target.sig
  ]

positionFields :: Int -> Int -> Int -> [Maybe Target] -> [Pair]
positionFields depth index total prefix =
  [ "depth" .= depth, "stateIndex" .= index, "stateCount" .= total
  , "prefix" .= map (maybe JSON.Null (JSON.object . targetFields)) prefix
  ]

eventName :: ExplorationEvent -> Text
eventName = \case
  ExploringCall{currentCall} -> maybe "invariant-wait" (const "invariant-call") currentCall.target
  LevelFinished{} -> "invariant-level-finished"
  CheckingInvariant{} -> "invariant-state"

eventFields :: ExplorationEvent -> [Pair]
eventFields = \case
  ExploringCall{..} -> positionFields depth stateIndex stateCount prefix <> case currentCall.target of
    Nothing -> ["function" .= ("NoCall" :: Text)]
    Just target -> targetFields target <>
      [ "functionIndex" .= currentCall.functionIndex, "functionCount" .= currentCall.functionCount
      , "caller" .= fmap (T.pack . show) currentCall.caller
      ]
  LevelFinished{..} ->
    [ "depth" .= depth, "reachedStates" .= reachedStates, "partials" .= partialCount
    , "issues" .= issueCount, "counterexamples" .= probeCount
    ]
  CheckingInvariant{..} -> positionFields depth stateIndex stateCount prefix <> targetFields checkTarget

-- | Runs @act@ as an activity in hevm's progress log, telling the client first.
during :: App m => Exploration -> ExplorationEvent -> m a -> m a
during exploration event act = Progress.withActivity (eventName event) (eventFields event) $
  liftIO (exploration.progress event) >> act

report :: MonadIO m => Exploration -> ExplorationEvent -> m ()
report exploration event = do
  liftIO $ exploration.progress event
  Progress.emit (eventName event) (eventFields event)

-- | Frontier sizes and accumulated transition diagnostics. Probe diagnostics
-- retain the first failing call to each target, as in the Foundry runner.
explorationStatus :: MonadIO m => Exploration -> m ([Int], Transition)
explorationStatus exploration = liftIO $
  (,) <$> (map length <$> readIORef exploration.levels) <*> readIORef exploration.outcomes

-- | States reached by exactly the requested number of calls or context-only steps.
-- A level is executed once, even when multiple properties search it.
exploreLevel :: App m => SolverGroup -> Fetcher Symbolic m -> IterConfig -> Exploration -> Int -> m [InvState]
exploreLevel solvers fetcher iterConf exploration depth
  | depth < 0 = pure []
  | otherwise = do
      known <- liftIO $ readIORef exploration.levels
      case drop depth known of
        states:_ -> do
          Progress.emit "invariant-cache-hit" ["depth" .= depth, "states" .= length states]
          pure states
        [] -> do
          previous <- exploreLevel solvers fetcher iterConf exploration (depth - 1)
          let opts = exploration.options
          let total = length previous
          result <- Progress.withActivity "invariant-level" ["depth" .= depth, "stateCount" .= total] $
            fmap mconcat $ forM (zip [1..] previous) $ \(index, st) ->
              nextStatesWithProgress (during exploration . ExploringCall depth index total (callTargets st))
                solvers opts.postcondition fetcher iterConf opts.callConfig opts.senders
                opts.targets exploration.visited st
          conf <- readConfig
          when conf.debug $ liftIO $ putStrLn $ "Invariant states after " <> show depth
            <> " calls: " <> show (length result.states) <> " new"
          liftIO $ do
            modifyIORef' exploration.levels (<> [result.states])
            modifyIORef' exploration.outcomes $ \old -> (old <> result)
              { states = [], probes = List.foldl' addProbe old.probes result.probes }
          report exploration LevelFinished
            { depth, reachedStates = length result.states, partialCount = length result.partials
            , issueCount = length result.issues, probeCount = length result.probes }
          pure result.states
  where
    addProbe :: [Probe] -> Probe -> [Probe]
    addProbe found p = if any (sameFunction p) found then found else found <> [p]
    sameFunction :: Probe -> Probe -> Bool
    sameFunction a b = case (reverse a.state.calls, reverse b.state.calls) of
      (x@Call{}:_, y@Call{}:_) -> x.target.addr == y.target.addr && callSig x.target.sig == callSig y.target.sig
      _ -> False

-- | A property call. An absent origin preserves the explored state's origin;
-- otherwise the supplied origin is used only for this check. Checks execute
-- on copies of reached states, so their writes cannot affect other checks.
data Check = Check
  { target :: Target
  , caller :: Expr EAddr
  , origin :: Maybe (Expr EAddr)
  , gas :: Word64
  , calldata :: (Expr Buf, [Prop])
  , postcondition :: Postcondition
  -- | Some clients only check properties after a contract call. Waiting still
  -- contributes frontier states and counts toward the depth in either case.
  , checkAfterNoCall :: Bool
  }

data Counterexample = Counterexample
  { state :: InvState
  , call :: Call
  , leaf :: Expr End
  , model :: SMTCex
  }

data CheckResult = CheckResult
  { counterexample :: Maybe Counterexample
  -- | All models already returned for this check, including the first one.
  -- Search still stops at the first state with a counterexample.
  , counterexamples :: [Counterexample]
  , partials :: [Expr End]
  -- | the partials described with the source locations and contracts of the checked state
  , partialMessages :: [Text]
  , issues :: [Text]
  }

noCheckResult :: CheckResult
noCheckResult = CheckResult Nothing [] [] [] []

checkInvariant :: App m => SolverGroup -> Fetcher Symbolic m -> VeriOpts -> Check -> InvState -> m CheckResult
checkInvariant _ _ _ check st
  | not (checksState check st) = pure noCheckResult
checkInvariant solvers fetcher opts check st = Progress.withActivity "invariant-check"
  (targetFields check.target <> ["depth" .= length st.calls, "caller" .= T.pack (show check.caller)]) $ do
  let initial = maybe st.vm (\a -> st.vm & set (#tx % #origin) a) check.origin
      call = Call check.target check.caller (fst check.calldata) initial.block.timestamp
        initial.block.number initial.tx.origin (Lit 0) TransferValue (Lit 0, Lit 0)
  vm <- liftIO $ stToIO $ execStateT
    (startCall check.target.addr check.caller check.gas (callSig check.target.sig) check.calldata) initial
  (ends, results) <- verify solvers fetcher opts vm check.postcondition Nothing
  let examples = [Counterexample st call leaf model | Cex (leaf, model) <- results]
  pure CheckResult
    { counterexample = listToMaybe examples
    , counterexamples = examples
    , partials = [p | p@Partial {} <- ends]
    , partialMessages = [T.pack str | (_, str) <- groupPartials vm.srcLookup vm.env.contracts ends]
    , issues = [T.pack (getUnknownStr u) | Unknown u <- results] <> [T.pack e | Error e <- results]
    }

checksState :: Check -> InvState -> Bool
checksState check st = check.checkAfterNoCall || case reverse st.calls of
  NoCall{}:_ -> False
  _ -> True

-- | Search an inclusive range of depths, stopping at the first counterexample
-- for this check. Exploration is cached across calls for other checks. Partial
-- paths and solver issues are returned even when a counterexample is found.
searchInvariant :: App m
  => SolverGroup -> Fetcher Symbolic m -> VeriOpts -> Exploration -> (Int, Int) -> Check -> m CheckResult
searchInvariant solvers fetcher opts exploration (first, lastDepth) check =
  Progress.withActivity "invariant-search"
    ["firstDepth" .= max 0 first, "maxDepth" .= lastDepth, "invariant" .= callSig check.target.sig] $
    go (max 0 first) noCheckResult
  where
    go depth acc
      | depth > lastDepth = pure acc
      | otherwise = exploreLevel solvers fetcher opts.iterConf exploration depth >>= \case
          [] -> pure acc
          states -> visit depth (length states) 1 acc states
    visit depth _ _ acc [] = go (depth + 1) acc
    visit depth total index acc (st:rest) = do
      result <- if checksState check st
        then during exploration (CheckingInvariant depth index total (callTargets st) check.target) $
          checkInvariant solvers fetcher opts check st
        else pure noCheckResult
      let merged = (result :: CheckResult)
            { partials = acc.partials <> result.partials
            , partialMessages = acc.partialMessages <> result.partialMessages
            , issues = acc.issues <> result.issues
            }
      case merged.counterexample of
        Just _ -> pure merged
        Nothing -> visit depth total (index + 1) merged rest

-- | A replayable transaction, including decoded ABI arguments, value and
-- delays relative to the state before each call, including prior cheatcodes.
data ConcreteCall = ConcreteCall
  { target :: Addr
  , caller :: Addr
  , origin :: Addr
  , value :: W256
  , valueTransfer :: ValueTransfer
  , sig :: Sig
  , arguments :: [AbiValue]
  , calldata :: ByteString
  , timestamp :: W256
  , blockNumber :: W256
  , delay :: (W256, W256)
  }
  | ConcreteNoCall
  { timestamp :: W256
  , blockNumber :: W256
  , delay :: (W256, W256)
  }

concreteAddr :: SMTCex -> Expr EAddr -> Expr EAddr
concreteAddr model = \case
  a@(SymAddr _) -> LitAddr $ Map.findWithDefault 0xdeadbeef a model.addrs
  a -> a

-- | Materialize every call using the same model. Clients can replay these
-- through their own executor for coverage, shrinking and result validation.
concretizeCalls :: App m => Block -> SMTCex -> [Call] -> m (Err [ConcreteCall])
concretizeCalls block model calls = case (concreteWord block.timestamp, concreteWord block.number) of
  (Just time, Just number) -> go time number calls
  _ -> pure $ Left "could not concretize the starting block context"
  where
    go _ _ [] = pure $ Right []
    go time number (call@NoCall{}:rest) = do
      let timestamp = wordValue time call.timestamp
          blockNumber = wordValue number call.blockNumber
          concrete = ConcreteNoCall timestamp blockNumber
            (wordValue 0 $ fst call.delay, wordValue 0 $ snd call.delay)
      fmap (concrete :) <$> go timestamp blockNumber rest
    go time number (call@Call{}:rest) = do
      bytes <- calldataFromCex model call.calldata call.target.sig
      let Sig _ types = call.target.sig
          timestamp = wordValue time call.timestamp
          blockNumber = wordValue number call.blockNumber
          address a = case concreteAddr model a of
            LitAddr value -> Right value
            _ -> Left "could not concretize invariant call address"
          materialized = do
            calldata <- bytes
            arguments <- case decodeBuf types (ConcreteBuf $ BS.drop 4 calldata) of
              (CAbi args, "") -> Right args
              _ -> Left "could not decode invariant counterexample"
            target <- address call.target.addr
            caller <- address call.caller
            origin <- address call.origin
            Right ConcreteCall { target, caller, origin, sig = call.target.sig, arguments, calldata,
              value = wordValue 0 call.value, valueTransfer = call.valueTransfer,
              timestamp, blockNumber, delay = (wordValue 0 $ fst call.delay, wordValue 0 $ snd call.delay) }
      case materialized of
        Left err -> pure $ Left err
        Right concrete -> fmap (concrete :) <$> go timestamp blockNumber rest
    wordValue :: W256 -> Expr EWord -> W256
    wordValue fallback = fromMaybe fallback . concreteWord
    concreteWord :: Expr EWord -> Maybe W256
    concreteWord expression = case Expr.simplify <$> subModel model expression of
      Right (Lit value) -> Just value
      _ -> Nothing

-- | Execute a materialized transaction. A failing last call is returned for
-- the client to classify; intermediate calls must succeed in 'replayCalls'.
replayCall :: App m
  => Fetcher Concrete m -> Word64 -> VM Concrete -> ConcreteCall
  -> m (VM Concrete, Either EvmError (Expr Buf))
replayCall _ _ vm call@ConcreteNoCall{} = do
  next <- liftIO $ stToIO $ execStateT (startNoCall (Lit call.timestamp) (Lit call.blockNumber)) vm
  pure (next, Right $ ConcreteBuf "")
replayCall fetcher gas vm call@ConcreteCall{} = Stepper.interpret fetcher initial $ do
  Stepper.evm $ startCallWithValue (LitAddr call.target) (LitAddr call.caller) gas (Lit call.value) call.valueTransfer
    (callSig call.sig) (ConcreteBuf call.calldata, [])
  result <- Stepper.execFully
  (, result) <$> Stepper.evm get
  where
    initial = vm & set (#block % #timestamp) (Lit call.timestamp)
      & set (#block % #number) (Lit call.blockNumber) & set (#tx % #origin) (LitAddr call.origin)

replayCalls :: App m
  => Fetcher Concrete m -> Word64 -> VM Concrete -> SMTCex -> [Call] -> m (Err (VM Concrete))
replayCalls fetcher gas initial model calls = concretizeCalls initial.block model calls >>= \case
  Left err -> pure $ Left err
  Right concrete -> foldM step (Right initial) (zip [1 :: Int ..] concrete)
  where
    step (Left err) _ = pure $ Left err
    step (Right vm) (i, call) = replayCall fetcher gas vm call >>= \case
      (next, Right _) -> pure $ Right next
      _ -> pure $ Left $ "call " <> show i <> " failed in the concrete replay"

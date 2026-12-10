-- | Fuzzes the invariant driver against concrete execution of random call
-- sequences on random contracts and call configurations.
module EVM.Invariant.DriverFuzz (tests) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.IO.Class (liftIO)
import Data.Bits (shiftL)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.List (nub, (\\))
import Data.Map qualified as Map
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import Test.Tasty (TestTree, testGroup, adjustOption)
import Test.Tasty.HUnit (assertFailure)
import Test.Tasty.QuickCheck hiding (Failure, Success)
import Optics.Core hiding (elements)

import EVM (initialContract, symbolify)
import EVM.ABI (AbiType(..), AbiValue(..), Sig(..), callSig, selector)
import EVM.Effects (App, runEnv)
import EVM.Concrete (createAddress)
import EVM.Exec (ethrunAddress)
import EVM.Expr qualified as Expr
import EVM.Fetch qualified as Fetch
import EVM.Invariant
import EVM.Invariant.Driver
import EVM.Solvers (Solver(..), defMemLimit, withSolvers)
import EVM.SymExec (Postcondition, VeriOpts(..), checkAssertions, defaultVeriOpts)
import EVM.Test.Asm qualified as Asm
import EVM.Test.Helpers (loadVM, testEnv)
import EVM.Types hiding (Env)

tests :: TestTree
tests = testGroup "invariant-driver-fuzz"
  [ adjustOption (\(QuickCheckTests n) -> QuickCheckTests (if n == 100 then 20 else n)) $
      testProperty "driver-agrees-with-concrete-runs" $ forAll genSetup $ \s ->
        ioProperty $ runEnv testEnv $ agrees s
  ]

-- Functions are @f<i>(uint256)@, each a list of guarded statements; property
-- @check<j>()@ returns false when all of its conditions hold.
data Atom = Arg | Slot Int | CallValue | BlockTime | Number | Caller | TxOrigin | SelfBalance | TLoad | Const W256
  deriving Show

data Cmp = CEq | CLt | CGt
  deriving Show

data Cond = Cond Atom Cmp Atom
  deriving Show

data Action = Store Int Atom Atom | TStore Atom | Abort | AssertFail
  deriving Show

data Stmt = Stmt [Cond] Action
  deriving Show

data Item = I Op | Label Int | Ref Int

runtimeCode :: Setup -> ByteString
runtimeCode s = Asm.asm (map resolve items)
  where
    entries = [(fnSig i, i) | i <- [0 .. length s.functions - 1]]
      <> [(checkSig j, 100 + j) | j <- [0 .. length s.checks - 1]]
    items = [push 0, I OpCalldataload, push 224, I OpShr]
      <> concat [[I (OpDup 1), push (selectorWord sig), I OpEq, Ref l, I OpJumpi] | (sig, l) <- entries]
      <> [push 0, push 0, I OpRevert]
      <> concat (zipWith body [0 ..] s.functions)
      <> concat (zipWith check [100 ..] s.checks)
    body i stmts = [Label i] <> concat (zipWith (stmt i) [0 ..] stmts) <> [I OpStop]
    stmt i k (Stmt conds action) = let skip = 1000 + 100 * i + k in
      conj conds <> [I OpIszero, Ref skip, I OpJumpi] <> act action <> [Label skip]
    check l conds = [Label l] <> conj conds
      <> [I OpIszero, push 0, I OpMstore, push 32, push 0, I OpReturn]
    conj [] = [push 1]
    conj (c:cs) = cond c <> concatMap (\c' -> cond c' <> [I OpAnd]) cs
    cond (Cond a cmp b) = atom b <> atom a <> [I $ case cmp of CEq -> OpEq; CLt -> OpLt; CGt -> OpGt]
    atom = \case
      Arg -> [push 4, I OpCalldataload]
      Slot k -> [push (fromIntegral k), I OpSload]
      CallValue -> [I OpCallvalue]
      BlockTime -> [I OpTimestamp]
      Number -> [I OpNumber]
      Caller -> [I OpCaller]
      TxOrigin -> [I OpOrigin]
      SelfBalance -> [I OpSelfbalance]
      TLoad -> [push 0, I OpTload]
      Const c -> [push c]
    act = \case
      Store k a b -> atom b <> atom a <> [I OpAdd, push (fromIntegral k), I OpSstore]
      TStore a -> atom a <> [push 0, I OpTstore]
      Abort -> [push 0, push 0, I OpRevert]
      AssertFail -> [push (0x4e487b71 `shiftL` 224), push 0, I OpMstore, push 1, push 4, I OpMstore,
        push 0x24, push 0, I OpRevert]
    push = I . OpPush . Lit
    ordinals = Map.fromList $ zip [l | Label l <- items] [0 ..]
    resolve = \case
      I op -> Asm.I op
      Label _ -> Asm.I OpJumpdest
      Ref l -> Asm.Target (ordinals Map.! l)

creationCode :: ByteString -> ByteString
creationCode runtime = Asm.asm (header (BS.length (Asm.asm (header 0)))) <> runtime
  where
    size = fromIntegral (BS.length runtime)
    header offset = map (Asm.I . OpPush . Lit) [size, fromIntegral offset, 0]
      <> [Asm.I OpCodecopy] <> map (Asm.I . OpPush . Lit) [size, 0] <> [Asm.I OpReturn]

fnSig :: Int -> T.Text
fnSig i = "f" <> T.pack (show i) <> "(uint256)"

checkSig :: Int -> T.Text
checkSig j = "check" <> T.pack (show j) <> "()"

selectorWord :: T.Text -> W256
selectorWord sig = fromIntegral (abiKeccak (encodeUtf8 sig)).unFunctionSelector

panicOne :: ByteString
panicOne = BS.pack [0x4e, 0x48, 0x7b, 0x71] <> word256Bytes 1

data SenderSpec = Only [Addr] | Except [Addr] | Anyone
  deriving Show

data Step
  = StepCall Int W256 Addr W256 W256 W256 -- ^ function, argument, sender, value, time and block delay
  | StepWait W256 W256
  deriving Show

data Setup = Setup
  { functions :: [[Stmt]]
  , checks :: [[Cond]]
  , depth :: Int
  , senders :: SenderSpec
  , callerIsOrigin :: Bool
  , maxValue :: W256
  , valueTransfer :: ValueTransfer
  , maxTimeDelay :: Maybe W256
  , maxBlockDelay :: Maybe W256
  , allowNoCalls :: Bool
  , pruneStates :: Bool
  , checkAfterNoCall :: Bool
  , checkOrigin :: Maybe Addr
  , balances :: [(Addr, W256)]
  , contractBalance :: W256
  , samples :: [[Step]]
  }
  deriving Show

senderPool :: [Addr]
senderPool = [0x10000, 0x20000, 0x30000]

genSetup :: Gen Setup
genSetup = do
  depth <- frequency [(2, pure 1), (5, pure 2), (3, pure 3)]
  callerIsOrigin <- arbitrary
  senders <- if callerIsOrigin then Only <$> someOf senderPool else frequency
    [(5, Only <$> someOf senderPool), (2, Except <$> someOf senderPool), (1, pure Anyone)]
  maxValue <- frequency [(3, pure 0), (2, fromIntegral <$> choose (1, 5 :: Int))]
  valueTransfer <- elements [TransferValue, MintValue]
  maxTimeDelay <- frequency [(2, pure Nothing), (1, pure (Just 0)), (2, Just . fromIntegral <$> choose (1, 3 :: Int))]
  maxBlockDelay <- frequency [(2, pure Nothing), (1, pure (Just 0)), (2, Just . fromIntegral <$> choose (1, 2 :: Int))]
  allowNoCalls <- frequency [(2, pure False), (1, pure True)]
  checkAfterNoCall <- arbitrary
  balances <- forM (ethrunAddress : senderPool) $ \a -> (a,) <$> elements [0, 3, 10, 1000]
  contractBalance <- elements [0, 5]
  checkOrigin <- frequency [(3, pure Nothing), (1, Just <$> elements (0xcafe : senderPool))]
  let consts = nub $ [0, 1, 2, 3] <> map fromIntegral senderPool <> [maxValue | maxValue /= 0]
  nFunctions <- if depth == 3 then choose (1, 2) else choose (1, 3)
  functions <- vectorOf nFunctions (genFunction consts)
  checks <- vectorOf 2 $ frequency [(3, pure 1), (1, pure 2)] >>= flip vectorOf (genCheckCond consts)
  pruneStates <- arbitrary
  let s = Setup { samples = [], .. }
  samples <- vectorOf 40 $ choose (1, depth) >>= flip vectorOf (genStep s consts)
  pure s { samples }
  where
    someOf xs = do
      n <- choose (1, 2)
      take n <$> shuffle xs

genAtom :: [W256] -> Gen Atom
genAtom consts = frequency
  [ (4, pure Arg), (4, Slot <$> choose (0, 1)), (4, Const <$> elements consts)
  , (1, pure CallValue), (1, pure BlockTime), (1, pure Number), (1, pure Caller)
  , (1, pure TxOrigin), (1, pure SelfBalance), (1, pure TLoad)
  ]

genFunction :: [W256] -> Gen [Stmt]
genFunction consts = do
  body <- frequency [(2, chain), (3, choose (1, 3) >>= flip vectorOf (genStmt consts))]
  -- reverts until enough time or blocks passed, so waiting can matter
  lock <- frequency [(3, pure []), (1, (\a c -> [Stmt [Cond a CLt (Const c)] Abort]) <$> elements [BlockTime, Number] <*> elements [1, 2, 3])]
  pure $ lock <> body
  where
    -- a counter that takes one call per step; the steps are in reverse so
    -- that one call takes only one of them
    chain = do
      k <- choose (0, 1)
      extra <- frequency [(1, pure []), (1, pure <$> (Cond <$> genAtom consts <*> genCmp <*> genAtom consts))]
      rest <- frequency [(2, pure []), (1, pure <$> genStmt consts)]
      pure $ [Stmt (Cond (Slot k) CEq (Const c) : extra) (Store k (Const (c + 1)) (Const 0)) | c <- [2, 1, 0]] <> rest

genStmt :: [W256] -> Gen Stmt
genStmt consts = frequency [(3, machineStep), (7, randomStmt consts)]
  where
    -- reaching a later value needs the earlier steps in order
    machineStep = do
      k <- choose (0, 1)
      c <- elements [0, 1, 2]
      pure $ Stmt [Cond (Slot k) CEq (Const c)] (Store k (Const (c + 1)) (Const 0))

randomStmt :: [W256] -> Gen Stmt
randomStmt consts = do
  action <- frequency
    [ (3, (\k -> Store k (Slot k) (Const 1)) <$> choose (0, 1))
    , (3, Store <$> choose (0, 1) <*> genAtom consts <*> pure (Const 0))
    , (3, Store <$> choose (0, 1) <*> genAtom consts <*> genAtom consts)
    , (1, TStore <$> genAtom consts)
    , (1, pure Abort)
    , (2, pure AssertFail)
    ]
  -- an unguarded revert would make the whole function revert
  let reverts = case action of Abort -> True; AssertFail -> True; _ -> False
  n <- if reverts then choose (1, 2) else frequency [(3, pure 0), (2, pure 1), (1, pure 2)]
  conds <- vectorOf n (Cond <$> genAtom consts <*> genCmp <*> genAtom consts)
  pure $ Stmt conds action

-- | False in the zeroed initial state, so violations take some calls.
genCheckCond :: [W256] -> Gen Cond
genCheckCond consts = frequency
  [ (6, Cond <$> slot <*> elements [CEq, CGt] <*> (Const <$> elements [1, 2, 3]))
  , (2, Cond <$> slot <*> pure CGt <*> slot)
  , (1, Cond <$> elements [BlockTime, Number, SelfBalance] <*> pure CGt <*> (Const <$> elements consts))
  , (1, Cond TxOrigin CEq . Const <$> elements (map fromIntegral senderPool))
  ]
  where slot = Slot <$> choose (0, 1)

genCmp :: Gen Cmp
genCmp = elements [CEq, CLt, CGt]

genStep :: Setup -> [W256] -> Gen Step
genStep s consts = frequency $ [(4, call)] <> [(1, StepWait <$> timeDelay <*> blockDelay) | s.allowNoCalls]
  where
    call = StepCall <$> choose (0, length s.functions - 1) <*> argument <*> sender <*> value
      <*> timeDelay <*> blockDelay
    argument = frequency [(4, elements consts), (1, fromIntegral <$> choose (0, 10 :: Int)), (1, pure maxBound)]
    sender = elements $ case s.senders of
      Only as -> as
      Except as -> (senderPool \\ as) <> [0x40000]
      Anyone -> senderPool <> [0x40000, 0xcafe]
    value = if s.maxValue == 0 then pure 0
      else oneof [elements [0, s.maxValue], fromIntegral <$> choose (0, fromIntegral s.maxValue :: Int)]
    timeDelay = maybe (elements [0, 1, 2, 3, 100]) (\k -> fromIntegral <$> choose (0, fromIntegral k :: Int)) s.maxTimeDelay
    blockDelay = maybe (pure 0) (\k -> fromIntegral <$> choose (0, fromIntegral k :: Int)) s.maxBlockDelay

deploy :: App m => Setup -> m (VM Concrete)
deploy s = do
  vm <- loadVM (creationCode (runtimeCode s)) >>= maybe (internalError "could not deploy fuzzed contract") pure
  require (vm.state.callEnv.contract == LitAddr contractAddr) "fuzzed contract deployed at an unexpected address"
  let fund (a, b) = Map.alter (Just . set #balance (Lit b) . fromMaybe (initialContract (RuntimeCode (ConcreteRuntimeCode "")))) (LitAddr a)
  pure $ vm & over (#env % #contracts) (\cs -> foldr fund cs ((contractAddr, s.contractBalance) : s.balances))

-- | Where 'loadVM' deploys. A wait resets the frame, so the VM's current contract does not name it.
contractAddr :: Addr
contractAddr = addrOf (createAddress ethrunAddress 1)

addrOf :: Expr EAddr -> Addr
addrOf = \case
  LitAddr a -> a
  a -> internalError $ "symbolic address in a concrete run: " <> show a

balanceOf :: VM Concrete -> Addr -> W256
balanceOf vm a = maybe 0 (forceLit . Expr.simplify . (.balance)) (Map.lookup (LitAddr a) vm.env.contracts)

require :: App m => Bool -> String -> m ()
require ok msg = unless ok $ liftIO $ assertFailure msg

toConcrete :: Setup -> VM Concrete -> Step -> ConcreteCall
toConcrete s vm = \case
  StepWait dt dn -> ConcreteNoCall (time + dt) (number + blockDelay dn) (dt, blockDelay dn)
  StepCall fn arg sender value dt dn ->
    let origin = if s.callerIsOrigin then sender else addrOf vm.tx.origin
        paid = case s.valueTransfer of
          TransferValue -> min value (balanceOf vm origin)
          MintValue -> value
    in ConcreteCall
      { target = contractAddr, caller = sender, origin, value = paid, valueTransfer = s.valueTransfer
      , sig = Sig ("f" <> T.pack (show fn)) [AbiUIntType 256], arguments = [AbiUInt 256 (fromIntegral arg)]
      , calldata = selector (fnSig fn) <> word256Bytes arg
      , timestamp = time + dt, blockNumber = number + blockDelay dn, delay = (dt, blockDelay dn) }
  where
    time = forceLit vm.block.timestamp
    number = forceLit vm.block.number
    blockDelay dn = if isJust s.maxBlockDelay then dn else 0

-- | Runs one step and checks how it moved value. A normal transfer must be
-- affordable, and a reverted call or a wait must not move any value.
execStep :: App m => VM Concrete -> ConcreteCall -> m (VM Concrete, Either EvmError (Expr Buf))
execStep vm call = do
  (next, result) <- replayCall Fetch.noRpcConcreteFetcher maxBound vm call
  let contract = contractAddr
      moved a = (balanceOf vm a, balanceOf next a)
  case call of
    ConcreteNoCall{} -> require (next.env.contracts == vm.env.contracts) "a wait changed accounts"
    ConcreteCall{} -> do
      let (o0, o1) = moved call.origin
          (c0, c1) = moved contract
          v = call.value
          expected = case (result, call.valueTransfer) of
            (Left _, _) -> (o0, c0)
            (Right _, TransferValue) -> (o0 - v, c0 + v)
            (Right _, MintValue) -> (o0, c0 + v)
      when (call.valueTransfer == TransferValue) $
        require (o0 >= v) $ "origin cannot afford the value: " <> render call
      require ((o1, c1) == expected) $ "balances after " <> render call <> ": origin and contract "
        <> show (o1, c1) <> ", expected " <> show expected
  pure (next, result)

holds :: App m => Setup -> VM Concrete -> Int -> m Bool
holds s vm j = do
  let call = ConcreteCall
        { target = contractAddr, caller = 0xcafe, origin = fromMaybe (addrOf vm.tx.origin) s.checkOrigin, value = 0
        , valueTransfer = TransferValue, sig = Sig ("check" <> T.pack (show j)) [], arguments = []
        , calldata = selector (checkSig j), timestamp = forceLit vm.block.timestamp
        , blockNumber = forceLit vm.block.number, delay = (0, 0) }
  (_, result) <- replayCall Fetch.noRpcConcreteFetcher maxBound vm call
  pure $ case result of
    Right buf -> Expr.simplify (Expr.bufLength buf) == Lit 32 && Expr.simplify (Expr.readWord (Lit 0) buf) == Lit 1
    Left _ -> False

-- | Depths at which a property failed, and functions that failed an assertion
-- at a depth. A sequence ends at its first reverting call, as in the driver.
data Observed = Observed
  { violations :: [(Int, Int)]
  , assertions :: [(Int, Int)]
  }

instance Semigroup Observed where
  a <> b = Observed (a.violations <> b.violations) (a.assertions <> b.assertions)

observe :: App m => Setup -> VM Concrete -> m Observed
observe s vm0 = do
  initial <- checkAll 0 vm0
  runs <- forM s.samples (go 1 vm0)
  pure $ foldr (<>) (Observed initial []) runs
  where
    nChecks = length s.checks
    checkAll d vm = do
      ok <- mapM (holds s vm) [0 .. nChecks - 1]
      pure [(j, d) | (j, False) <- zip [0 ..] ok]
    go _ _ [] = pure $ Observed [] []
    go d vm (step:rest) = do
      (next, result) <- execStep vm (toConcrete s vm step)
      case (step, result) of
        (StepCall fn _ _ _ _ _, Left err) -> pure $ Observed [] [(fn, d) | isPanicOne err]
        (_, Left _) -> pure $ Observed [] []
        (StepWait{}, Right _) | not s.checkAfterNoCall -> go (d + 1) next rest
        (_, Right _) -> do
          vs <- checkAll d next
          (Observed vs [] <>) <$> go (d + 1) next rest

isPanicOne :: EvmError -> Bool
isPanicOne = \case
  Revert (ConcreteBuf bs) -> bs == panicOne
  _ -> False

render :: ConcreteCall -> String
render = \case
  c@ConcreteCall{} -> show (callSig c.sig, c.arguments, c.caller, c.origin, c.value, c.timestamp, c.blockNumber, c.delay)
  c@ConcreteNoCall{} -> "wait " <> show (c.timestamp, c.blockNumber, c.delay)

targetsOf :: Setup -> [Target]
targetsOf s = [Target (LitAddr $ contractAddr) "Fuzz" (Sig ("f" <> T.pack (show i)) [AbiUIntType 256]) | i <- [0 .. length s.functions - 1]]

checkOf :: Setup -> Int -> Check
checkOf s j = Check (Target (LitAddr $ contractAddr) "Fuzz" (Sig name [])) (LitAddr 0xcafe) (LitAddr <$> s.checkOrigin) maxBound
  (ConcreteBuf (selector $ name <> "()"), []) returnsTrue s.checkAfterNoCall
  where name = "check" <> T.pack (show j)

returnsTrue :: Postcondition
returnsTrue _ = \case
  Success _ _ buf _ -> PAnd (PEq (Expr.bufLength buf) (Lit 32)) (PEq (Expr.readWord (Lit 0) buf) (Lit 1))
  Failure {} -> PBool False
  _ -> PBool True

explorationOf :: Setup -> Bool -> ExplorationConfig
explorationOf s prune = ExplorationConfig (targetsOf s) senders calls (checkAssertions [0x01]) prune
  where
    senders = case s.senders of
      Only as -> OneOf as
      Except as -> NoneOf as
      Anyone -> AnySender
    calls = CallConfig
      { gas = maxBound, maxTimeDelay = s.maxTimeDelay, maxBlockDelay = s.maxBlockDelay
      , callerIsOrigin = s.callerIsOrigin, maxValue = s.maxValue, valueTransfer = s.valueTransfer
      , allowNoCalls = s.allowNoCalls }

-- | Why a materialized sequence is not one the configuration allows, if it is not.
outOfBounds :: Setup -> VM Concrete -> [ConcreteCall] -> Maybe String
outOfBounds s vm0 = go (forceLit vm0.block.timestamp) (forceLit vm0.block.number) (addrOf vm0.tx.origin)
  where
    go _ _ _ [] = Nothing
    go time number origin (c:rest) = firstProblem
      [ (c.timestamp < time || c.blockNumber < number, "context moved backwards")
      , (c.delay /= (c.timestamp - time, c.blockNumber - number), "delay does not match the context")
      , (maybe False (fst c.delay >) s.maxTimeDelay, "time delay above its bound")
      , (maybe (snd c.delay /= 0) (snd c.delay >) s.maxBlockDelay, "block delay above its bound")
      , (c.timestamp >= 2 ^ (64 :: Int), "timestamp above 2^64")
      , case c of
          ConcreteNoCall{} -> (not s.allowNoCalls || c.delay == (0, 0), "wait not allowed")
          ConcreteCall{} -> (badCall origin c, "call not allowed")
      ] (render c) `orElse` go c.timestamp c.blockNumber (nextOrigin origin c) rest
    badCall origin c = c.value > s.maxValue || c.valueTransfer /= s.valueTransfer
      || c.target /= contractAddr
      || (if s.callerIsOrigin then c.origin /= c.caller else c.origin /= origin)
      || case s.senders of
           Only as -> c.caller `notElem` as
           Except as -> c.caller `elem` as
           Anyone -> False
    nextOrigin origin = \case
      c@ConcreteCall{} -> c.origin
      ConcreteNoCall{} -> origin
    firstProblem problems what = case [msg | (True, msg) <- problems] of
      msg:_ -> Just $ msg <> ": " <> what
      [] -> Nothing
    orElse (Just a) _ = Just a
    orElse Nothing b = b

materialize :: App m => Setup -> VM Concrete -> SMTCex -> [Call] -> m [ConcreteCall]
materialize s vm0 model calls = do
  concrete <- concretizeCalls vm0.block model calls >>= either internalError pure
  forM_ (outOfBounds s vm0 concrete) $ \msg -> require False $ "counterexample outside the configuration: " <> msg
  pure concrete

runAll :: App m => VM Concrete -> [ConcreteCall] -> m (VM Concrete)
runAll = foldM $ \vm c -> do
  (next, result) <- execStep vm c
  require (either (const False) (const True) result) $ "counterexample step reverts concretely: " <> render c
  pure next

agrees :: App m => Setup -> m Property
agrees s = do
  vm0 <- deploy s
  observed <- observe s vm0
  withSolvers Z3 1 (Just 10) defMemLimit $ \solvers -> do
    let fetcher = Fetch.oracle solvers Nothing Fetch.noRpc
        search exploration j = searchInvariant solvers fetcher defaultVeriOpts exploration (0, s.depth) (checkOf s j)
    main <- newExploration (explorationOf s s.pruneStates) (symbolify vm0)
    results <- mapM (search main) [0 .. length s.checks - 1]
    _ <- exploreLevel solvers fetcher defaultVeriOpts.iterConf main s.depth
    (_, transitions) <- explorationStatus main
    other <- newExploration (explorationOf s (not s.pruneStates)) (symbolify vm0)
    lastResult <- search other (length s.checks - 1)
    (_, otherTransitions) <- explorationStatus other

    forM_ (zip [0 ..] results) $ \(j, r) -> forM_ r.counterexample $ \cex -> do
      require (s.checkAfterNoCall || not (endsWithWait cex.state.calls)) "property checked right after a wait"
      vm <- materialize s vm0 cex.model cex.state.calls >>= runAll vm0
      replayed <- replayCalls Fetch.noRpcConcreteFetcher maxBound vm0 cex.model cex.state.calls >>= either internalError pure
      require ((replayed.env.contracts, replayed.block.timestamp, replayed.block.number)
        == (vm.env.contracts, vm.block.timestamp, vm.block.number)) "replayCalls disagrees with the step-by-step replay"
      ok <- holds s vm j
      require (not ok) $ "check" <> show j <> " holds on the replayed counterexample"
    forM_ transitions.probes $ \p -> do
      require (length p.state.calls <= s.depth) "probe beyond the depth bound"
      concrete <- materialize s vm0 p.cex p.state.calls
      vm <- runAll vm0 (init concrete)
      case drop (length concrete - 1) concrete of
        [c@ConcreteCall{}] -> do
          (_, result) <- execStep vm c
          require (either isPanicOne (const False) result) $ "probe does not fail its assertion concretely: " <> render c
        _ -> require False "probe does not end with a call"

    let inconclusive :: [CheckResult] -> Transition -> Bool
        inconclusive rs ts = any (\r -> not (null r.issues && null r.partials)) rs
          || not (null ts.issues && null ts.partials)
        complete = not (inconclusive results transitions)
        found :: CheckResult -> Maybe Int
        found r = length . (.state.calls) <$> r.counterexample
        firstViolation j = case [d | (j', d) <- observed.violations, j' == j] of
          [] -> Nothing
          ds -> Just (minimum ds)
    when complete $ do
      forM_ (zip [0 ..] results) $ \(j, r) -> case (found r, firstViolation j) of
        (Nothing, Just d) -> require False $ "check" <> show j <> " fails concretely at depth " <> show d
          <> " but the driver found no counterexample"
        (Just d', Just d) | d' > d -> require False $ "check" <> show j <> " fails concretely at depth " <> show d
          <> " but the driver's first counterexample is at depth " <> show d'
        _ -> pure ()
      forM_ (nub observed.assertions) $ \(fn, d) ->
        require (any (\p -> lastSig p == Just (fnSig fn) && length p.state.calls <= d) transitions.probes) $
          "f" <> show fn <> " fails an assertion concretely at depth " <> show d <> " but the driver reported no probe"
    let compared = complete && not (inconclusive [lastResult] otherTransitions)
    when compared $
      require (found (last results) == found lastResult) $ "pruning " <> show s.pruneStates
        <> " on a shared exploration finds " <> show (found (last results)) <> ", pruning "
        <> show (not s.pruneStates) <> " on a fresh one finds " <> show (found lastResult)
    pure $ tabulate "depth" [show s.depth]
      $ tabulate "outcome" [if not complete then "inconclusive" else if null observed.violations then "no violation" else "violation"]
      $ tabulate "first driver counterexample" [maybe "none" (("depth " <>) . show) (found =<< listToMaybe results)]
      $ tabulate "first concrete violation" [maybe "none" (("depth " <>) . show) (firstViolation 0)]
      $ tabulate "probes" [show (length transitions.probes)]
      $ property True
  where
    endsWithWait calls = case reverse calls of
      NoCall{}:_ -> True
      _ -> False
    lastSig p = case reverse p.state.calls of
      Call{target}:_ -> Just (callSig target.sig)
      _ -> Nothing

{-# LANGUAGE ImplicitParams #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE TemplateHaskell #-}

module EVM where

import Prelude hiding (exponent, Foldable(..))

import Optics.Core
import Optics.State
import Optics.State.Operators
import Optics.Zoom

import EVM.ABI
import EVM.Blob (maxBlobsPerTx)
import EVM.Expr (readStorage, concStoreContains, writeStorage, readByte, readWord, writeWord,
  writeByte, bufLength, indexWord, readBytes, copySlice, wordToAddr, maybeLitByteSimp, maybeLitWordSimp, maybeLitAddrSimp)
import EVM.Expr qualified as Expr
import EVM.Keccak (concreteKeccakValues)
import EVM.Keccak.Preimages qualified as Preimages
import EVM.HashCons qualified as HashCons
import EVM.FeeSchedule (FeeSchedule (..))
import EVM.FeeSchedule qualified as Fees (blsG1MsmDiscountTable, blsG2MsmDiscountTable, blsMsmCost, feeSchedule)
import EVM.Merge qualified as Merge
import EVM.Op
import EVM.Requests (systemAddress)
import EVM.Precompiled qualified
import EVM.Types
import EVM.Types qualified as Expr (Expr(Gas))
import EVM.Sign qualified
import EVM.StateGas qualified as StateGas
import EVM.Concrete qualified as Concrete
import EVM.Concrete.Memory qualified as Memory
import EVM.CheatsTH
import EVM.Effects (Config (..))

import Control.Monad (unless, when)
import Control.Monad.ST (ST, RealWorld)
import Control.Monad.State.Strict (MonadState, State, execState, get, gets, lift, modify', put)
import Data.Bits (FiniteBits, countLeadingZeros, finiteBitSize)
import Data.ByteArray qualified as BA
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Unsafe qualified as BS.Unsafe
import Data.ByteString.Char8 qualified as BS8
import Data.ByteString.Base16 qualified as BS16
import Data.ByteString.Lazy (fromStrict)
import Data.ByteString.Lazy qualified as LS
import Data.ByteString.Char8 qualified as Char8
import Data.DoubleWord (Int256, Word128(..), Word256(..))
import Data.Either (partitionEithers)
import Data.Either.Extra (maybeToEither)
import Data.Foldable (Foldable(..))
import Data.Containers.ListUtils (nubOrdOn)
import Data.List (delete, isPrefixOf)
import Data.List.Split (splitOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, fromJust, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Set (insert, member, fromList)
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Text (unpack, pack)
import Data.Text.Encoding (decodeUtf8With)
import Data.Text.Encoding.Error (lenientDecode)
import Data.Tree
import Data.Tree.Zipper qualified as Zipper
import Data.Typeable
import Data.Vector qualified as V
import Data.Vector.Storable qualified as VS
import Data.Vector.Storable.Mutable qualified as VS.Mutable
import Data.Vector.Storable.ByteString (vectorToByteString, byteStringToVector)
import Data.Word (Word8, Word64)
import Text.Read (readMaybe)
import Witch (into, tryFrom, unsafeInto, tryInto)

import Crypto.Hash (Digest, SHA256, RIPEMD160)
import Crypto.Hash qualified as Crypto
import Crypto.Number.ModArithmetic (expFast)
import Crypto.PubKey.ECC.ECDSA qualified as ECDSA
import Crypto.PubKey.ECC.Prim (isPointValid)
import Crypto.PubKey.ECC.Types (CurveName(SEC_p256r1), Point(Point), getCurveByName)

-- EIP-7954. A standalone VM may override this for testing. The initcode
-- limit follows the runtime limit, without wrapping very large overrides.
amsterdamCodeSize :: W256
amsterdamCodeSize = 65536

initCodeLimit :: W256 -> W256
initCodeLimit runtime = if runtime > maxBound `div` 2 then maxBound else runtime * 2

defaultVMOpts :: forall t. VMOps t => VMOpts t
defaultVMOpts = VMOpts
  { contract       = emptyContract
  , otherContracts = []
  , calldata       = mempty
  , value          = Lit 0
  , address        = LitAddr 0xacab
  , caller         = LitAddr 0
  , origin         = LitAddr 0
  , gas            = toGas maxBound
  , stateGas       = 0
  , gaslimit       = maxBound
  , baseFee        = Lit 0
  , blobBaseFee    = Lit 1
  , txBlobHashes   = Just []
  , priorityFee    = 0
  , coinbase       = LitAddr 0
  , number         = Lit 0
  , timestamp      = Lit 0
  , slotNumber     = asExprWord (defaultSlotNumber @t)
  , blockGaslimit  = maxBound
  , gasprice       = 0
  , maxCodeSize    = amsterdamCodeSize
  , prevRandao     = Lit 0
  , schedule       = Fees.feeSchedule
  , chainId        = 1
  , create         = False
  , baseState      = EmptyBase
  , txAccessList   = mempty
  , allowFFI       = False
  , freshAddresses = 0
  , beaconRoot     = 0
  , parentHash     = 0
  , txdataFloorGas = Fees.feeSchedule.g_transaction
  }

blankState :: VMOps t => ST RealWorld (FrameState t)
blankState = do
  memory <- ConcreteMemory <$> VS.Mutable.new 0
  pure $ FrameState
    { callEnv = CallEnvironment
      { contract     = LitAddr 0
      , codeContract = LitAddr 0
      , calldata     = mempty
      , callvalue    = Lit 0
      , caller       = LitAddr 0
      , static       = False
      }
    , code         = RuntimeCode (ConcreteRuntimeCode "")
    , pc           = 0
    , stack        = mempty
    , memory
    , memorySize   = 0
    , symMemorySize = Nothing
    , gas          = initialGas
    , reservoir    = StateGas.open 0
    , returndata   = mempty
    , prank = noPrank
    , lastGasReading = Nothing
    , mayRefill = False
    }

-- | An "external" view of a contract's bytecode, appropriate for
-- e.g. @EXTCODEHASH@.
bytecode :: Getter Contract (Maybe (Expr Buf))
bytecode = #code % to f
  where f (InitCode _ _) = Just mempty
        f (RuntimeCode (ConcreteRuntimeCode bs)) = Just $ ConcreteBuf bs
        f (RuntimeCode (SymbolicRuntimeCode ops)) = Just $ Expr.fromList ops
        f (UnknownCode _) = Nothing

-- * Data accessors

currentContract :: VM t -> Maybe Contract
currentContract vm =
  Map.lookup vm.state.callEnv.codeContract vm.env.contracts

-- * Data constructors

initialSubState :: Expr EAddr -> Expr EAddr -> Expr EAddr -> Bool -> Expr EWord -> Map (Expr EAddr) [W256] -> SubState
initialSubState origin target coinbase isCreate value accessList =
  SubState mempty touched warmAddresses warmKeys mempty mempty
  where
    touched = if isCreate || value == Lit 0 then [origin] else [origin, target]
    warmAddresses = fromList $ [origin, target, coinbase]
      ++ map LitAddr ([1..0x11] ++ [0x100]) ++ Map.keys accessList
    warmKeys = fromList $ foldMap (uncurry (map . (,))) (Map.toList accessList)

makeVm :: VMOps t => VMOpts t -> ST RealWorld (VM t)
makeVm o = do
  -- SlotNumber is bounded when declared in SMT. Constrain custom
  -- symbolic inputs without adding unused block variables.
  slotConstraints <- case o.slotNumber of
    SlotNumber -> pure []
    Lit n
      | n > fromIntegral (maxBound :: Word64) -> internalError "VMOpts.slotNumber must fit in uint64"
      | otherwise -> pure []
    slot -> pure [Expr.inRange 64 slot]
  memory <- ConcreteMemory <$> VS.Mutable.new 0
  pure $ setEIP2935Storage o $ setEIP4788Storage o $ VM
    { result = Nothing
    , frames = mempty
    , tx = TxState
      { gasprice = o.gasprice
      , gaslimit = o.gaslimit
      , priorityFee = o.priorityFee
      , origin = o.origin
      , toAddr = o.address
      , value = o.value
      , subState = initialSubState o.origin o.address o.coinbase o.create o.value o.txAccessList
      , isCreate = o.create
      , isSystem = False
      , accountReads = mempty
      , slotReads = mempty
      , txBlobHashes = o.txBlobHashes
      , txReversion = Map.fromList ((o.address,o.contract):o.otherContracts)
      , txdataFloorGas = o.txdataFloorGas
      }
    , logs = []
    , traces = Zipper.fromForest []
    , block = block
    , state = FrameState
      { callEnv = CallEnvironment
        { contract = o.address
        , codeContract = o.address
        , calldata = fst o.calldata
        , callvalue = o.value
        , caller = o.caller
        , static = False
        }
      , pc = 0
      , stack = mempty
      , memory
      , memorySize = 0
      , symMemorySize = Nothing
      , code = o.contract.code
      , gas = o.gas
      , reservoir = StateGas.open o.stateGas
      , returndata = mempty
      , prank = noPrank
      , lastGasReading = Nothing
      , mayRefill = False
      }
    , env = env
    , burned = initialGas
    , exploration = emptyExploration
    , constraints = slotConstraints <> snd o.calldata
    , config = RuntimeConfig
      { allowFFI = o.allowFFI
      , allowCheatCodes = True
      , allowInternalExpectRevert = False
      , baseState = o.baseState
      , recordKeccakPreImgs = True
      , arbitraryStorage = mempty
      , randomValues = mempty
      }
    , cheats = CheatState
        { forks = Seq.singleton (ForkState env block mempty "")
        , currentFork = 0
        , osEnv = mempty
        , expectedRevert = Nothing
        , randomCalls = 0
        , arbitraryAccounts = mempty
        }
    , srcLookup = Nothing
    , labels = mempty
    , keccakPreImgs = fromList []
    }
    where
    env = Env
      { chainId = o.chainId
      , contracts = Map.fromList ((o.address,o.contract):o.otherContracts)
      , blockHashes = Nothing
      , freshAddresses = o.freshAddresses
      , freshGasVals = 0
      , callWorld = Lit 0
      , callCounts = mempty
      }
    block = Block
      { coinbase = o.coinbase
      , timestamp = o.timestamp
      , slotNumber = o.slotNumber
      , number = o.number
      , prevRandao = o.prevRandao
      , maxCodeSize = o.maxCodeSize
      , gaslimit = o.blockGaslimit
      , baseFee = o.baseFee
      , blobBaseFee = o.blobBaseFee
      , schedule = o.schedule
      }

-- https://eips.ethereum.org/EIPS/eip-4788
setEIP4788Storage :: VMOpts t -> VM t -> VM t
setEIP4788Storage o vm = do
  let beaconRootsAddress = LitAddr 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02
  case Map.lookup beaconRootsAddress vm.env.contracts of
    Just beaconRootsContract -> do
      -- https://eips.ethereum.org/EIPS/eip-4788#pseudocode
      -- https://eips.ethereum.org/EIPS/eip-4788#block-processing
      -- > Clients may decide to omit an explicit EVM call and directly set the
      -- > storage values. Note: While this is a valid optimization for Ethereum
      -- > mainnet, it could be problematic on non-mainnet situations in case
      -- > a different contract is used.
      let
        historyBufferLength = 8191
        timestampIdx = Expr.mod o.timestamp (Lit historyBufferLength)
        rootIdx = Expr.add timestampIdx (Lit historyBufferLength)
        storage =
          Expr.writeStorage timestampIdx o.timestamp .
          Expr.writeStorage rootIdx (Lit o.beaconRoot) $
          beaconRootsContract.storage
      vm {
        env = vm.env {
          contracts = Map.insert beaconRootsAddress
                                 (beaconRootsContract { storage } :: Contract)
                                 vm.env.contracts
        }
      }
    Nothing -> vm

-- https://eips.ethereum.org/EIPS/eip-2935
setEIP2935Storage :: VMOpts t -> VM t -> VM t
setEIP2935Storage o vm = do
  let historyStorageAddress = LitAddr 0x0000F90827F1C53a10cb7A02335B175320002935
  case Map.lookup historyStorageAddress vm.env.contracts of
    Just historyContract -> do
      let
        historyBufferLength = 8191
        slotIdx = Expr.mod (Expr.sub o.number (Lit 1)) (Lit historyBufferLength)
        storage = Expr.writeStorage slotIdx (Lit o.parentHash) historyContract.storage
      vm {
        env = vm.env {
          contracts = Map.insert historyStorageAddress
                                 (historyContract { storage } :: Contract)
                                 vm.env.contracts
        }
      }
    Nothing -> vm

-- | Initialize an abstract contract with unknown code
unknownContract :: Expr EAddr -> Contract
unknownContract addr = Contract
  { code        = UnknownCode addr
  , storage     = AbstractStore addr Nothing
  , tStorage    = AbstractStore addr Nothing
  , origStorage = AbstractStore addr Nothing
  , balance     = Balance addr
  , nonce       = Nothing
  , codehash    = hashcode (UnknownCode addr)
  , opIxMap     = mempty
  , external    = False
  , chainStorage = False
  }

-- | Initialize an abstract contract with known code
abstractContract :: ContractCode -> Expr EAddr -> Contract
abstractContract code addr = Contract
  { code        = code
  , storage     = AbstractStore addr Nothing
  , tStorage    = ConcreteStore mempty -- transient storage is empty when a transaction starts
  , origStorage = AbstractStore addr Nothing
  , balance     = Balance addr
  , nonce       = if isCreation code then Just 1 else Just 0
  , codehash    = hashcode code
  , opIxMap     = mkOpIxMap code
  , external    = False
  , chainStorage = False
  }

-- | Initialize an empty contract without code
emptyContract :: Contract
emptyContract = initialContract (RuntimeCode (ConcreteRuntimeCode ""))

-- | Initialize empty contract with given code
initialContract :: ContractCode -> Contract
initialContract code = Contract
  { code        = code
  , storage     = ConcreteStore mempty
  , tStorage    = ConcreteStore mempty
  , origStorage = ConcreteStore mempty
  , balance     = Lit 0
  , nonce       = if isCreation code then Just 1 else Just 0
  , codehash    = hashcode code
  , opIxMap     = mkOpIxMap code
  , external    = False
  , chainStorage = False
  }

isCreation :: ContractCode -> Bool
isCreation = \case
  InitCode _ _  -> True
  RuntimeCode _ -> False
  UnknownCode _ -> False

-- * Opcode dispatch (exec1)

-- | Update program counter
next :: (?op :: Word8) => EVM t ()
next = modifying' (#state % #pc) (+ (opSize ?op))

getOpW8 :: forall (t :: VMType) . FrameState t -> Word8
getOpW8 state = case state.code of
      UnknownCode _ -> internalError "Cannot execute unknown code"
      InitCode conc _ -> BS.index conc state.pc
      RuntimeCode (ConcreteRuntimeCode bs) -> BS.index bs state.pc
      RuntimeCode (SymbolicRuntimeCode ops) ->
        fromMaybe (internalError "could not analyze symbolic code") $
          maybeLitByteSimp $ ops V.! state.pc

getOpName :: forall (t :: VMType) . FrameState t -> [Char]
getOpName state = intToOpName $ fromEnum $ getOpW8 state

-- | Replaces the word @atom@ by @val@ in the frames' stacks and memory, the buffers and
-- the contracts' storage and balances. Only sound together with a path condition that
-- @atom == val@: terms it does not reach keep @atom@, which that condition then pins.
substVM :: Expr EWord -> Expr EWord -> VM Symbolic -> VM Symbolic
substVM atom val =
  over #state frameState . over #frames (map (over #state frameState)) . over (#env % #contracts) (fmap contract)
  where
    sub :: Expr a -> Expr a
    sub e = let e' = Expr.substWord atom val e in if e' == e then e else Expr.simplify e'
    frameState fs = fs
      { stack = map sub fs.stack
      , memory = case fs.memory of
          SymbolicMemory b -> SymbolicMemory (sub b)
          m -> m
      , symMemorySize = fmap sub fs.symMemorySize
      , returndata = sub fs.returndata
      , callEnv = fs.callEnv { calldata = sub fs.callEnv.calldata, callvalue = sub fs.callEnv.callvalue }
      }
    contract = over #storage sub . over #tStorage sub . over #balance sub

-- | A merge can leave an ITE between literals where a memory offset or size is
-- expected, e.g. a length picked by a ternary. Accessing memory there would make
-- it symbolic for the rest of the path, so the path forks on the ITE instead,
-- and the instruction runs again with each literal.
--
-- Otherwise, when the argument depends on a subterm with at most 'maxMemArgSplit' values,
-- e.g. the length of a short dynamic argument, the path forks on its values, each
-- substituted into the state, so memory stays concrete for the rest of the path.
splitMergedMemArg :: forall (t :: VMType). Typeable t => Config -> VM t -> Maybe (EVM t ())
splitMergedMemArg conf vm = case eqT @t @Symbolic of
  Just Refl | not vm.exploration.mergeState.msActive, vm.state.pc < opslen vm.state.code ->
    -- with fewer items than the op takes, it underruns the stack: forking first would only
    -- delay that, and a fork on an argument it never reads splits the path for nothing
    let (arity, args) = memArgs (getOp (getOpW8 vm.state))
        symArgs = [ (i, x) | length vm.state.stack >= arity, i <- args
                  , Just x <- [preview (ix i) vm.state.stack]
                  , isNothing (maybeLitWordSimp x) ]
    in listToMaybe $
      [ forkOnSubterm conf.maxDepth [atom] [(v, [[v]]) | (v, _) <- cases] $ \v ->
          assign' (#state % #stack % ix i) (fromJust (lookup v cases))
      | (i, x) <- symArgs, Just (atom, cases) <- [Expr.splitLitIte x] ]
      -- the argument is set to its value too: the atom is a subterm of the argument simplified,
      -- which the stack may not hold as is, and then substituting it would change nothing
      <> [ forkOnSubterm conf.maxDepth [atom] [(k, [[k]]) | (k, _) <- vals] $ \k -> do
             modify' (substVM atom (Lit k))
             assign' (#state % #stack % ix i) (Lit (fromJust (lookup k vals)))
         | conf.maxMemArgSplit > 0
         -- memory staying concrete is of no use to an op that ends the frame
         , not (halts (getOp (getOpW8 vm.state)))
         , (i, x) <- symArgs
         , Just ([atom], groups) <- [Expr.enumerateViaSmallSubterm conf.maxMemArgSplit vm.constraints x]
         , let vals = nubOrdOn fst [(k, ev) | (ev, kss) <- groups, [k] <- kss]
         , not (null vals) ]
  _ -> Nothing
  where
    halts :: GenericOp Word8 -> Bool
    halts = \case
      OpReturn -> True
      OpRevert -> True
      _ -> False
    -- the items an op takes, and which of them are memory offsets or sizes
    memArgs :: GenericOp Word8 -> (Int, [Int])
    memArgs = \case
      OpMload -> (1, [0])
      OpMstore -> (2, [0])
      OpMstore8 -> (2, [0])
      OpSha3 -> (2, [0, 1])
      OpCalldatacopy -> (3, [0, 2])
      OpCodecopy -> (3, [0, 2])
      OpReturndatacopy -> (3, [0, 2])
      OpExtcodecopy -> (4, [1, 3])
      OpMcopy -> (3, [0, 1, 2])
      OpReturn -> (2, [0, 1])
      OpRevert -> (2, [0, 1])
      OpLog n -> (2 + fromIntegral n, [0, 1])
      OpCall -> (7, [3, 4, 5, 6])
      OpCallcode -> (7, [3, 4, 5, 6])
      OpDelegatecall -> (6, [2, 3, 4, 5])
      OpStaticcall -> (6, [2, 3, 4, 5])
      OpCreate -> (3, [1, 2])
      OpCreate2 -> (4, [1, 2])
      _ -> (0, [])

-- | Executes the EVM one step
exec1 :: forall (t :: VMType). (VMOps t, Typeable t) => Config ->  EVM t ()
{-# SPECIALIZE exec1 :: Config -> EVM Concrete () #-}
{-# SPECIALIZE exec1 :: Config -> EVM Symbolic () #-}
exec1 conf = do
  vm <- get

  let
    -- Convenient aliases
    stk  = vm.state.stack
    self = vm.state.callEnv.contract
    this = fromMaybe (internalError "state contract") (Map.lookup self vm.env.contracts)
    fees@FeeSchedule {..} = vm.block.schedule
    doStop = finishFrame (FrameReturned mempty)
    litSelf = maybeLitAddrSimp self

  if isJust litSelf && isPrecompileAddr' (fromJust litSelf) then do
    -- call to precompile
    let ?op = 0x00 -- dummy value
    let calldatasize = bufLength vm.state.callEnv.calldata
    copyBytesToMemory vm.state.callEnv.calldata calldatasize (Lit 0) (Lit 0)
    executePrecompile (fromJust litSelf) vm.state.gas (Lit 0) calldatasize (Lit 0) (Lit 0) []
    vmx <- get
    case vmx.state.stack of
      -- A symbolic precompile may have stopped without pushing a status.
      _ | isJust vmx.result -> pure ()
      Args1 x _ -> case x of
        Lit 0 -> vmError PrecompileFailure
        Lit _ -> use (#state % #returndata) >>= finishFrame . FrameReturned
        e -> unexpectedSymArg "precompile returned a symbolic value" [e]
      _ ->
        underrun

  else if vm.state.pc >= opslen vm.state.code
    then doStop

    else case vm.state.code of
     RuntimeCode (SymbolicRuntimeCode ops)
       | let b = ops V.! vm.state.pc, isNothing (maybeLitByteSimp b) ->
         partial $ UnexpectedSymbolicArg vm.state.pc self "<symbolic>" "symbolic opcode" (wrap [b])
     _ | Just split <- splitMergedMemArg conf vm -> split
     _ -> do
      let ?conf = conf
      let ?op = getOpW8 vm.state
      case getOp (?op) of

        OpPush0 -> {-# SCC "OpPush0" #-} do
          limitStack 1 $
            burn g_base $ do
              next
              push 0

        OpPush n' -> {-# SCC "OpPushN" #-} do
          let n = into n'
              offset = vm.state.pc + 1
              !xs = case vm.state.code of
                UnknownCode _ -> internalError "Cannot execute unknown code"
                InitCode conc _ -> literalWord $ word $ padRight n $ BS.take n (BS.drop offset conc)
                RuntimeCode (ConcreteRuntimeCode bs)
                  | n == 2, offset < BS.length bs - 1 ->
                      let highByte = into (BS.index bs offset)
                          lowByte = into (BS.index bs (offset + 1))
                          immediate = highByte * 256 + lowByte
                      in literalWord (W256 (Word256 (Word128 0 0) (Word128 0 immediate)))
                  | otherwise -> literalWord $ word $ BS.take n $ BS.drop offset bs
                RuntimeCode (SymbolicRuntimeCode ops) ->
                  let bytes = V.take n $ V.drop offset ops
                  in fromExprWord $ readWord (Lit 0) $ Expr.fromList $ padLeft' 32 bytes
          limitStack 1 $
            burn g_verylow $ do
              next
              pushOperand xs

        OpDupN{} -> burn g_verylow $ stackAccess vm.state
        OpSwapN{} -> burn g_verylow $ stackAccess vm.state
        OpExchange{} -> burn g_verylow $ stackAccess vm.state

        OpDup i -> {-# SCC "OpDup" #-}
          case preview (ix (into i - 1)) stk of
            Nothing -> underrun
            Just y ->
              limitStack 1 $
                burn g_verylow $ do
                  next
                  pushOperand y

        OpSwap depth -> {-# SCC "OpSwap" #-}
          let finish = maybe underrun $ \xs -> burn g_verylow $ next >> assign' (#state % #stack) xs
          in finish $ case (depth, stk) of
            ( 1, xA:                               xB:xs) -> Just (xB:                               xA:xs)
            ( 2, xA: a:                            xB:xs) -> Just (xB: a:                            xA:xs)
            ( 3, xA: a:b:                          xB:xs) -> Just (xB: a:b:                          xA:xs)
            ( 4, xA: a:b:c:                        xB:xs) -> Just (xB: a:b:c:                        xA:xs)
            ( 5, xA: a:b:c:d:                      xB:xs) -> Just (xB: a:b:c:d:                      xA:xs)
            ( 6, xA: a:b:c:d:e:                    xB:xs) -> Just (xB: a:b:c:d:e:                    xA:xs)
            ( 7, xA: a:b:c:d:e:f:                  xB:xs) -> Just (xB: a:b:c:d:e:f:                  xA:xs)
            ( 8, xA: a:b:c:d:e:f:g:                xB:xs) -> Just (xB: a:b:c:d:e:f:g:                xA:xs)
            ( 9, xA: a:b:c:d:e:f:g:h:              xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:              xA:xs)
            (10, xA: a:b:c:d:e:f:g:h:i:            xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:            xA:xs)
            (11, xA: a:b:c:d:e:f:g:h:i:j:          xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:j:          xA:xs)
            (12, xA: a:b:c:d:e:f:g:h:i:j:k:        xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:j:k:        xA:xs)
            (13, xA: a:b:c:d:e:f:g:h:i:j:k:l:      xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:j:k:l:      xA:xs)
            (14, xA: a:b:c:d:e:f:g:h:i:j:k:l:m:    xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:j:k:l:m:    xA:xs)
            (15, xA: a:b:c:d:e:f:g:h:i:j:k:l:m:n:  xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:j:k:l:m:n:  xA:xs)
            (16, xA: a:b:c:d:e:f:g:h:i:j:k:l:m:n:o:xB:xs) -> Just (xB: a:b:c:d:e:f:g:h:i:j:k:l:m:n:o:xA:xs)
            _ -> Nothing

        OpLog n -> {-# SCC "OpLog" #-}
          notStatic $
          case stk of
            (Args2 xOffset xSize xs) ->
              if length xs < (into n)
              then underrun
              else do
                bytes <- readMemory xOffset xSize
                let (topics, xs') = splitAt (into n) xs
                    logs'         = (LogEntry (WAddr self) bytes (map asExprWord topics)) : vm.logs
                burnLog xSize n $
                  accessMemoryRange xOffset xSize $ do
                    traceLog (WAddr self) bytes (map asExprWord topics)
                    next
                    assign' (#state % #stack) xs'
                    assign #logs logs'
            _ ->
              underrun

        OpStop -> {-# SCC "OpStop" #-} doStop

        OpAdd -> {-# SCC "OpAdd" #-} stackOp2 g_verylow Expr.add
        OpMul -> {-# SCC "OpMul" #-} stackOp2 g_low Expr.mul
        OpSub -> {-# SCC "OpSub" #-} stackOp2 g_verylow Expr.sub

        OpDiv -> {-# SCC "OpDiv" #-} stackOp2 g_low Expr.div

        OpSdiv -> {-# SCC "OpSdiv" #-} stackOp2 g_low Expr.sdiv

        OpMod -> {-# SCC "OpMod" #-} stackOp2 g_low Expr.mod

        OpSmod -> {-# SCC "OpSmod" #-} stackOp2 g_low Expr.smod
        OpAddmod -> {-# SCC "OpAddmod" #-} stackOp3 g_mid Expr.addmod
        OpMulmod -> {-# SCC "OpMulmod" #-} stackOp3 g_mid Expr.mulmod

        OpLt -> {-# SCC "OpLt" #-} stackOp2 g_verylow Expr.lt
        OpGt -> {-# SCC "OpGt" #-} stackOp2 g_verylow Expr.gt
        OpSlt -> {-# SCC "OpSlt" #-} stackOp2 g_verylow Expr.slt
        OpSgt -> {-# SCC "OpSgt" #-} stackOp2 g_verylow Expr.sgt

        OpEq -> {-# SCC "OpEq" #-} stackOp2 g_verylow Expr.eq
        OpIszero -> {-# SCC "OpIszero" #-} stackOp1 g_verylow Expr.iszero

        OpAnd -> {-# SCC "OpAnd" #-} stackOp2 g_verylow Expr.and
        OpOr -> {-# SCC "OpOr" #-} stackOp2 g_verylow Expr.or
        OpXor -> {-# SCC "OpXor" #-} stackOp2 g_verylow Expr.xor
        OpNot -> {-# SCC "OpNot" #-} stackOp1 g_verylow Expr.not

        OpByte -> {-# SCC "OpByte" #-} case eqT @t @Concrete of
          Just Refl -> stackOp2 g_verylow Concrete.byteAt
          Nothing -> stackOp2 g_verylow (\i w -> fromExprWord $ Expr.padByte $ Expr.indexWord (asExprWord i) (asExprWord w))

        OpShl -> {-# SCC "OpShl" #-} stackOp2 g_verylow Expr.shl
        OpShr -> {-# SCC "OpShr" #-} stackOp2 g_verylow Expr.shr
        OpSar -> {-# SCC "OpSar" #-} stackOp2 g_verylow Expr.sar
        OpClz -> {-# SCC "OpClz" #-} stackOp1 g_low Expr.clz

        -- more accurately referred to as KECCAK
        OpSha3 -> {-# SCC "OpSha3" #-}
          case stk of
            Args2 xOffset xSize xs ->
              burnSha3 xSize $
                accessMemoryRange xOffset xSize $ do
                  buf <- readMemory xOffset xSize
                  let simplified = case buf of
                        ConcreteBuf _ -> buf
                        _ -> Expr.concKeccakSimpExpr buf
                  hash <- case simplified of
                    orig@(ConcreteBuf bs) ->
                      whenSymbolicElse
                        (do
                          -- Folding nested hashes must retain their preimages for SMT assumptions.
                          let facts = [PEq (Keccak input) (Lit h) | (input, h) <- toList (concreteKeccakValues buf)]
                          modifying' #constraints (facts <>)
                          pure $ HashCons.hashConsExpr (Keccak orig)
                        )
                        (do
                          let kc = keccak' bs
                          when vm.config.recordKeccakPreImgs $
                            modifying' #keccakPreImgs (insert (bs, kc))
                          pure $ Lit kc
                        )
                    _ -> pure $ HashCons.hashConsExpr (Keccak (fromMaybe buf (Expr.canonKeccakBuf buf)))
                  next
                  assign' (#state % #stack) (fromExprWord hash : xs)
            _ -> underrun

        OpAddress -> {-# SCC "OpAddress" #-}
          limitStack 1 $
            burn g_base (next >> pushAddr self)

        OpBalance -> {-# SCC "OpBalance" #-}
          case stk of
            Args1 x xs -> forceAddr x (freshVarFallback xs) $ \a ->
              accessAndBurn a 0 $
                fetchAccountWithFallback a (freshVarFallback xs) $ \c -> do
                  next
                  assign' (#state % #stack) xs
                  pushSym c.balance
            [] -> underrun

        OpOrigin -> {-# SCC "OpOrigin" #-}
          limitStack 1 . burn g_base $
            next >> pushAddr vm.tx.origin

        OpCaller -> {-# SCC "OpCaller" #-}
          limitStack 1 . burn g_base $
            next >> pushAddr vm.state.callEnv.caller

        OpCallvalue -> {-# SCC "OpCallvalue" #-}
          limitStack 1 . burn g_base $
            next >> pushSym vm.state.callEnv.callvalue

        OpCalldataload -> {-# SCC "OpCalldataload" #-}
          case (eqT @t @Concrete, vm.state.callEnv.calldata) of
            (Just Refl, ConcreteBuf bs) -> stackOp1 g_verylow $ \offset ->
              case toWord64 offset of
                Just start | start < fromIntegral (BS.length bs) ->
                  word $ padRight 32 $ BS.take 32 $ BS.drop (fromIntegral start) bs
                _ -> 0
            (_, calldata) -> exprStackOp1 g_verylow $ \ind ->
              -- Expr.readWord wraps near 2^256. Calldata reads past the end return zero.
              case (ind, calldata) of
                (Lit i, ConcreteBuf bs) | i > fromIntegral (BS.length bs) -> Lit 0
                _ | Just u <- Expr.upperBound ind, u <= maxBound - 31 -> Expr.readWord ind calldata
                _ -> Expr.mul (Expr.lt ind (Lit (maxBound - 30))) (Expr.readWord ind calldata)

        OpCalldatasize -> {-# SCC "OpCalldatasize" #-}
          limitStack 1 . burn g_base $
            next >> pushSym (bufLength vm.state.callEnv.calldata)

        OpCalldatacopy -> {-# SCC "OpCalldatacopy" #-}
          case stk of
            Args3 xTo xFrom xSize xs ->
              burnCalldatacopy xSize $
                accessMemoryRange xTo xSize $ do
                  next
                  assign' (#state % #stack) xs
                  copyBytesToMemory vm.state.callEnv.calldata xSize xFrom xTo
            _ -> underrun

        OpCodesize -> {-# SCC "OpCodesize" #-}
          limitStack 1 . burn g_base $
            next >> pushSym (codelen vm.state.code)

        OpCodecopy -> {-# SCC "OpCodecopy" #-}
          case stk of
            Args3 memOffset codeOffset n xs ->
              burnCodecopy n $ do
                accessMemoryRange memOffset n $ do
                  next
                  assign' (#state % #stack) xs
                  case toBuf vm.state.code of
                    Just b -> copyBytesToMemory b n codeOffset memOffset
                    Nothing -> internalError "Cannot produce a buffer from UnknownCode"
            _ -> underrun

        OpGasprice -> {-# SCC "OpGasprice" #-}
          limitStack 1 . burn g_base $
            next >> push vm.tx.gasprice

        OpExtcodesize -> {-# SCC "OpExtcodesize" #-}
          case stk of
            Args1 x' xs -> forceAddr x' (freshVarFallback xs) $ \x ->
              accessAndBurn x g_extcode $
                let finish size = do
                      next
                      assign' (#state % #stack) xs
                      pushSym size
                in if vm.config.allowCheatCodes && (x == cheatCode || x == consoleAddr)
                   then finish (Lit 1)
                   else fetchAccountWithFallback x (freshVarFallback xs) $ \c ->
                     finish (maybe (CodeSize x) bufLength (view bytecode c))
            [] -> underrun

        OpExtcodecopy -> {-# SCC "OpExtcodecopy" #-}
          case stk of
            Args4 extAccount' memOffset codeOffset codeSize xs ->
              forceAddr extAccount' (unexpectedSymArgW "EXTCODECOPY") $ \extAccount -> do
                accessMemoryRange memOffset codeSize $
                  burnExtcodecopy extAccount codeSize $
                    fetchAccount extAccount $ \c -> do
                      next
                      assign' (#state % #stack) xs
                      case view bytecode c of
                        Just b -> copyBytesToMemory b codeSize codeOffset memOffset
                        Nothing -> unexpectedSymArg "Cannot copy from unknown code at" [extAccount]
            _ -> underrun

        OpReturndatasize -> {-# SCC "OpReturndatasize" #-}
          limitStack 1 . burn g_base $
            next >> pushSym (bufLength vm.state.returndata)

        OpReturndatacopy -> {-# SCC "OpReturndatacopy" #-}
          case stk of
            Args3 xTo xFrom xSize xs ->
              burnReturndatacopy xSize $
                accessMemoryRange xTo xSize $ do
                  next
                  assign' (#state % #stack) xs

                  let jump True = vmError ReturnDataOutOfBounds
                      jump False = copyBytesToMemory vm.state.returndata xSize xFrom xTo

                  case (xFrom, bufLength vm.state.returndata, xSize) of
                    (Lit f, Lit l, Lit sz) ->
                      jump $ l < f + sz || f + sz < f
                    _ -> do
                      let oob = Expr.lt (bufLength vm.state.returndata) (Expr.add xFrom xSize)
                          overflow = Expr.lt (Expr.add xFrom xSize) (xFrom)
                      branch conf.maxDepth (Expr.or oob overflow) jump
            _ -> underrun

        OpExtcodehash -> {-# SCC "OpExtcodehash" #-}
          case stk of
            Args1 x' xs -> forceAddr x' (freshVarFallback xs) $ \x ->
              accessAndBurn x 0 $ do
                fetchAccountWithFallback x (freshVarFallback xs) $ \c -> do
                   next
                   assign' (#state % #stack) xs
                   let hash = case view bytecode c of
                         Just b -> keccak b
                         Nothing -> CodeHash x
                   if accountEmpty c then push (W256 0)
                   -- emptiness then hinges on a symbolic balance, e.g. after a symbolic transfer of 0
                   else if codeEmpty c && c.nonce == Just 0 && isNothing (maybeLitWordSimp c.balance)
                     then pushSym $ Expr.simplify $ ITE (Expr.eq c.balance (Lit 0)) (Lit 0) hash
                   else pushSym hash
            [] ->
              underrun

        OpBlockhash -> {-# SCC "OpBlockhash" #-} do
          exprStackOp1 g_blockhash $ \i ->
            -- blockhash is 0 unless i is one of the 256 blocks before the current one
            let num = vm.block.number
                inRange = Expr.and (Expr.lt i num) (Expr.leq (Expr.sub num i) (Lit 256))
                hash = case (i, vm.env.blockHashes) of
                  (Lit l, Just ancestors) -> Lit (Map.findWithDefault 0 l ancestors)
                  -- Retain the synthetic VMTests convention for standalone VMs.
                  (Lit l, Nothing) -> (into l :: Integer) & show & Char8.pack & keccak' & Lit
                  _ -> BlockHash i
            in Expr.simplify $ ITE inRange hash (Lit 0)

        OpCoinbase -> {-# SCC "OpCoinbase" #-}
          limitStack 1 . burn g_base $
            next >> pushAddr vm.block.coinbase

        OpTimestamp -> {-# SCC "OpTimestamp" #-}
          limitStack 1 . burn g_base $
            next >> pushSym vm.block.timestamp

        OpNumber -> {-# SCC "OpNumber" #-}
          limitStack 1 . burn g_base $
            next >> pushSym vm.block.number

        OpPrevRandao -> {-# SCC "OpPrevRandao" #-} do
          limitStack 1 . burn g_base $
            next >> pushSym vm.block.prevRandao

        OpGaslimit -> {-# SCC "OpGaslimit" #-}
          limitStack 1 . burn g_base $
            next >> push (into vm.block.gaslimit)

        OpChainid -> {-# SCC "OpChainid" #-}
          limitStack 1 . burn g_base $
            next >> push vm.env.chainId

        OpSelfbalance -> {-# SCC "OpSelfbalance" #-}
          limitStack 1 . burn g_low $
            next >> pushSym this.balance

        OpBaseFee -> {-# SCC "OpBaseFee" #-}
          limitStack 1 . burn g_base $
            next >> pushSym vm.block.baseFee

        OpBlobhash -> {-# SCC "OpBlobhash" #-}
          exprStackOp1 g_verylow $ \idx ->
            let hashes = case (vm.tx.txBlobHashes, eqT @t @Symbolic) of
                  (Just hs, _) -> map Lit hs
                  (Nothing, Just Refl) ->
                    [ ITE (Expr.lt (Lit (fromIntegral i)) BlobCount) (BlobHash i) (Lit 0)
                    | i <- [0 .. maxBlobsPerTx - 1] ]
                  (Nothing, Nothing) -> []
                indexed = zip [0..] hashes
                select (i, h) rest = ITE (Expr.eq idx (Lit i)) h rest
            in case idx of
              Lit i -> fromMaybe (Lit 0) (lookup i indexed)
              _ -> foldr select (Lit 0) indexed

        OpBlobBaseFee -> {-# SCC "OpBlobBaseFee" #-}
          limitStack 1 . burn g_base $
            next >> pushSym vm.block.blobBaseFee

        OpSlotnum -> {-# SCC "OpSlotnum" #-}
          burn g_base . limitStack 1 $ next >> pushSym vm.block.slotNumber

        OpPop -> {-# SCC "OpPop" #-}
          case stk of
            _:xs -> burn g_base (next >> assign' (#state % #stack) xs)
            _    -> underrun

        OpMload -> {-# SCC "OpMload" #-}
          case stk of
            offset:xs -> burn g_verylow $ accessStackMemory offset 32 $ do
              next
              w <- loadMemoryWord offset
              assign' (#state % #stack) (w : xs)
            _ -> underrun

        OpMcopy -> {-# SCC "OpMcopy" #-}
          case stk of
            Args3 dstOff srcOff sz xs ->
              case sz of
                Lit sz' -> do
                  let words_copied = (sz' + 31) `div` 32
                  let g_mcopy = 3*words_copied -- memory access cost is part of accessMemoryRange
                  burn (g_verylow + (unsafeInto g_mcopy)) $
                    accessMemoryRange srcOff sz $ accessMemoryRange dstOff sz $ do
                      next
                      assign' (#state % #stack) xs
                      mcopy sz srcOff dstOff
                -- no gas for a symbolic size, but the memory still grows
                _ -> accessMemoryRange srcOff sz $ accessMemoryRange dstOff sz $ do
                  next
                  assign' (#state % #stack) xs
                  mcopy sz srcOff dstOff
            _ -> underrun
            where
            mcopy (Lit 0) _ _ = pure ()
            mcopy sz srcOff dstOff = do
                  m <- gets (.state.memory)
                  case m of
                    ConcreteMemory _ -> do
                      buf <- readMemory srcOff sz
                      copyBytesToMemory buf sz (Lit 0) dstOff
                    SymbolicMemory mem -> do
                      assign (#state % #memory) (SymbolicMemory $ copySlice srcOff dstOff sz mem mem)

        OpMstore -> {-# SCC "OpMstore" #-}
          case stk of
            offset:value:xs -> burn g_verylow $ accessStackMemory offset 32 $ do
              next
              assign' (#state % #stack) xs
              storeMemoryWord offset value
            _ -> underrun

        OpMstore8 -> {-# SCC "OpMstore8" #-}
          case stk of
            offset:value:xs -> burn g_verylow $ accessStackMemory offset 1 $ do
              next
              assign' (#state % #stack) xs
              storeMemoryByte offset value
            _ -> underrun

        OpSload -> {-# SCC "OpSload" #-}
          case stk of
            Args1 x xs ->
              let
                finalizeLoad readValue = do next; assign' (#state % #stack) (fromExprWord readValue : xs)

                symbolicRead :: EVM t () = if this.external
                  then accessStorage self x finalizeLoad
                  else let slot = HashCons.hashConsExpr (Expr.concKeccakOnePass x)
                           preMap = Preimages.fromRecorded vm.keccakPreImgs
                       in finalizeLoad $ HashCons.hashConsExpr (Expr.readStorageWithin' (pathSlotLimits vm.constraints) slot (Expr.filterStoreByReadSlot preMap slot this.storage))

                concreteRead :: EVM t () = burnStorageAccess self (forceLit x) $
                  if this.external
                    then accessStorage self x finalizeLoad
                    else finalizeLoad $ Lit $ accessConcreteStorage this.storage (forceLit x)
              in whenSymbolicElse symbolicRead concreteRead
            _ -> underrun

        OpSstore -> {-# SCC "OpSstore" #-}
          notStatic $
          case stk of
            Args2 x new xs ->
              let
                updateVMState :: EVM t () = do
                  next
                  assign' (#state % #stack) xs
                  modifying (#env % #contracts % ix self % #storage) (writeStorage x new)

                symbolicSstore :: EVM t () = do
                  when (vm.env.freshGasVals > 0 && mayRefundStorageGas this x new) possibleStateCredit
                  updateVMState

                -- the gas depends on the slot's value before the transaction, which a contract
                -- fetched via RPC may not have yet
                concreteSstore :: EVM t () = case self of
                  LitAddr a | this.external, not (Expr.concStoreContains x this.origStorage) ->
                    query $ PleaseFetchSlot a (forceLit x) $ \v -> do
                      modifying (#env % #contracts % ix self % #origStorage) (Expr.insertConcStoreBase (forceLit x) v)
                      unless (Expr.concStoreContains x this.storage) $
                        modifying (#env % #contracts % ix self % #storage) (Expr.insertConcStoreBase (forceLit x) v)
                      assign #result Nothing
                      use (#env % #contracts % at self) >>= \case
                        Just c -> knownSstore c
                        Nothing -> internalError $ "contract " <> show a <> " vanished during slot fetch"
                  _ -> knownSstore this

                knownSstore :: Contract -> EVM t ()
                knownSstore c0 = do
                  let
                    slot = forceLit x
                    currentVal = accessConcreteStorage c0.storage slot
                    newVal = forceLit new
                    originalVal = accessConcreteStorage c0.origStorage slot
                    changed = currentVal /= newVal
                    write = changed && currentVal == originalVal
                    restore = changed && newVal == originalVal
                  -- EIP-8037 refills are immediate, unlike execution refunds.
                  when (restore && originalVal == 0) $ refundStateGas StateGas.storageCost
                  when (changed && originalVal /= 0) $ do
                    when (newVal == 0) $ refund r_sclear
                    when (currentVal == 0) $ unRefund r_sclear
                  when restore $ refund g_storage_write
                  burn (if write then g_storage_write else 0) $
                    if write && originalVal == 0
                    then chargeStateGas StateGas.storageCost updateVMState
                    else updateVMState
              in
                -- Both pre-state gas gates precede even a lazy RPC slot read.
                whenSymbolicElse symbolicSstore $
                  ensureGas g_callstipend $ burnStorageAccess self (forceLit x) concreteSstore
            _ -> underrun

        OpTload -> {-# SCC "OpTload" #-}
          case stk of
            Args1 x xs -> do
              burn g_warm_storage_read $
                accessTStorage self x $ \y -> do
                  next
                  assign' (#state % #stack) (fromExprWord y : xs)
            _ -> underrun

        OpTstore -> {-# SCC "OpTstore" #-}
          notStatic $
          case stk of
            Args2 x new xs ->
              burn g_sload $ do
                next
                modifying (#env % #contracts % ix self % #tStorage) (writeStorage x new)
                assign' (#state % #stack) xs
            _ -> underrun

        OpJump -> {-# SCC "OpJump" #-}
          case stk of
            target:xs | Just Refl <- eqT @t @Concrete ->
              burn g_mid $ concreteJump target xs
            Args1 x xs ->
              burn g_mid $ withJumpTargetInRange conf x (vmError BadJumpDestination) $ \width ->
                forceConcreteLimitSz x width "JUMP: symbolic jumpdest" $ \x' ->
                  case tryInto x' of
                    Left _ -> vmError BadJumpDestination
                    Right i -> checkJump i xs
            _ -> underrun

        OpJumpi -> {-# SCC "OpJumpi" #-}
          case stk of
            target:condition:xs | Just Refl <- eqT @t @Concrete ->
              burn g_high $
                if condition == 0
                then assign' (#state % #stack) xs >> next
                else concreteJump target xs
            Args2 x cond xs -> withJumpTargetInRange conf x
              (burn g_high $ branch conf.maxDepth cond $ \case
                False -> assign' (#state % #stack) xs >> next
                True -> vmError BadJumpDestination) $ \width ->
              forceConcreteLimitSz x width "JUMPI: symbolic jumpdest" $ \maybeTarget ->
              burn g_high $
                let jump :: Bool -> EVM t ()
                    jump False = assign' (#state % #stack) xs >> next
                    jump _    = case tryInto maybeTarget of
                      Left _ -> vmError BadJumpDestination
                      Right jumpTarget -> checkJump jumpTarget xs
                    -- For Symbolic execution, try forward-jump merge first
                    symbolicMerge :: (t ~ Symbolic) => EVM Symbolic ()
                    symbolicMerge = case tryInto maybeTarget of
                      Left _ ->
                        -- Invalid destination - but we only error if we try to jump
                        -- Use branch to decide based on condition
                        branch conf.maxDepth cond $ \case
                          False -> assign' (#state % #stack) xs >> next
                          True -> vmError BadJumpDestination
                      Right jumpTarget -> do
                        let jumpSym :: Bool -> EVM Symbolic ()
                            jumpSym False = assign' (#state % #stack) xs >> next
                            jumpSym _    = checkJump jumpTarget xs
                        -- Check if we're already in merge mode (speculative execution)
                        ms <- use (#exploration % #mergeState)
                        if ms.msActive then
                          -- Inside speculation: follow a nested branch the side's
                          -- assumption decides, bail out on any other
                          case Merge.decide ms.msAssume cond of
                            Just c -> jumpSym c
                            Nothing -> assign #result $ Just $ VMFailure BadJumpDestination
                        else do
                          loc <- codeloc
                          seen <- use (#exploration % #iterations % at loc)
                          let returnAddrs = filter $ \case
                                Lit w -> w <= unsafeInto (maxBound :: Int) && isValidJumpDest vm (unsafeInto w)
                                _ -> False
                              -- A fork at the loop head already checks the bound. If we came
                              -- back without forking, this jump may be the only check.
                              repeated old = old.depth == vm.exploration.exploreDepth
                                          && returnAddrs old.stack == returnAddrs vm.state.stack
                          -- Speculation sets the PC directly, bypassing checkJump.
                          -- Invalid or undecidable targets must take the ordinary branch.
                          merged <- if maybe False repeated seen || not (isValidJumpDest vm jumpTarget)
                            then pure False
                            else Merge.tryMergeForwardJump conf (exec1 conf) (isValidJumpDest vm) vm.state.pc jumpTarget cond xs
                          when merged $ assign (#exploration % #iterations % at loc) $
                            Just (BranchVisit (maybe 0 (.visits) seen + 1) vm.state.stack vm.exploration.exploreDepth)
                          unless merged $ branchBounded conf cond jumpSym
                in case eqT @t @Symbolic of
                     Just Refl -> symbolicMerge
                     Nothing -> branch conf.maxDepth cond jump
            _ -> underrun

        OpPc -> {-# SCC "OpPc" #-}
          limitStack 1 . burn g_base $
            next >> push (unsafeInto vm.state.pc)

        OpMsize -> {-# SCC "OpMsize" #-}
          limitStack 1 . burn g_base $
            next >> pushSym (fromMaybe (Lit (into vm.state.memorySize)) vm.state.symMemorySize)

        OpGas -> {-# SCC "OpGas" #-}
          limitStack 1 . burn g_base $
            next >> pushGas

        OpJumpdest -> {-# SCC "OpJumpdest" #-} burn g_jumpdest next

        OpExp -> {-# SCC "OpExp" #-}
          -- NOTE: this can be done symbolically using unrolling like this:
          --       https://hackage.haskell.org/package/sbv-9.0/docs/src/Data.SBV.Core.Model.html#.%5E
          --       However, it requires symbolic gas, since the gas depends on the exponent
          case stk of
            base:exponent:xs ->
              burnExp exponent $ do
                next
                assign' (#state % #stack) $ Expr.exp base exponent : xs
            _ -> underrun

        OpSignextend -> {-# SCC "OpSignextend" #-} stackOp2 g_low Expr.sex

        OpCreate -> {-# SCC "OpCreate" #-}
          notStatic $
          case stk of
            Args3 xValue xOffset size xs -> withInitCodeSize vm.block.maxCodeSize size $ \xSize ->
              accessMemoryRange xOffset xSize $ burn (createCost fees xSize False) $ do
                -- handle `prank`
                let from' = fromMaybe self vm.state.prank.overrideCaller
                resetCaller <- use (#state % #prank % #resetCaller)
                when resetCaller $ assign (#state % #prank) noPrank

                touchAddress from'
                nonce <- zoom (#env % #contracts) $ do
                  contr <- use (at from')
                  pure $ (\c -> c.nonce) =<< contr

                newAddr <- createAddress from' nonce
                initCode <- readMemory xOffset xSize
                create from' xValue xs newAddr initCode
            _ -> underrun

        OpCall -> {-# SCC "OpCall" #-}
          case stk of
            Args7 xGas xTo' xValue xInOffset xInSize xOutOffset xOutSize xs ->
              branch conf.maxDepth (Expr.gt xValue (Lit 0)) $ \gt0 -> do
                let addrFallback = if conf.promiseNoReent then const expandingFallback
                                   else unexpectedSymArgW "unable to determine a call target"
                (if gt0 then notStatic else id) $
                  forceAddr xTo' addrFallback $ \xTo ->
                    case gasTryFrom xGas of
                      Left _ -> vmError IllegalOverflow
                      Right gas -> do
                        overrideC <- use $ #state % #prank % #overrideCaller
                        let delegateFallback = if conf.promiseNoReent then const fallback
                                               else unknownCode
                        delegateCall this gas xTo xTo xValue xInOffset xInSize xOutOffset xOutSize xs delegateFallback $
                          \callee -> do
                            let from' = fromMaybe self overrideC
                            zoom (#state % #callEnv) $ do
                              assign #callvalue xValue
                              assign #caller from'
                              assign #contract callee
                            transfer from' callee xValue
              where fallback = freshBufFallback xTo' xValue xInOffset xInSize xOutOffset xOutSize True xs
                    -- without a target, delegateCall doesn't run to expand the memory
                    expandingFallback = accessMemoryRange xInOffset xInSize $ accessMemoryRange xOutOffset xOutSize fallback
            _ -> underrun

        OpCallcode -> {-# SCC "OpCallcode" #-}
          case stk of
            Args7 xGas xTo' xValue xInOffset xInSize xOutOffset xOutSize xs ->
              forceAddr xTo' (unexpectedSymArgW "unable to determine a call target") $ \xTo ->
                case gasTryFrom xGas of
                  Left _ -> vmError IllegalOverflow
                  Right gas -> do
                    overrideC <- use $ #state % #prank % #overrideCaller
                    delegateCall this gas xTo self xValue xInOffset xInSize xOutOffset xOutSize xs unknownCode $ \_ -> do
                      zoom (#state % #callEnv) $ do
                        assign #callvalue xValue
                        assign #caller $ fromMaybe self overrideC
                      touchAccount self
            _ -> underrun

        OpReturn -> {-# SCC "OpReturn" #-}
          case stk of
            Args2 xOffset xSize _ ->
              accessMemoryRange xOffset xSize $ do
                output <- readMemory xOffset xSize
                let
                  maxsize = vm.block.maxCodeSize
                  creation = case vm.frames of
                    [] -> vm.tx.isCreate
                    frame:_ -> case frame.context of
                       CreationContext {} -> True
                       CallContext {} -> False
                if creation
                then forceConcrete xSize "RETURN of deployed code with symbolic size" $ \codesize ->
                  if codesize > maxsize
                  then
                    finishFrame (FrameErrored (MaxCodeSizeExceeded maxsize codesize))
                  else do
                    code <- readMemory xOffset (Lit codesize)
                    let size = unsafeInto codesize
                        frameReturned = burn (g_sha3word * ceilDiv size 32) $
                          chargeStateGas (StateGas.perByte * size) $
                            finishFrame (FrameReturned code)
                        frameErrored = finishFrame $ FrameErrored InvalidFormat
                    case readByte (Lit 0) code of
                      LitByte 0xef -> frameErrored
                      LitByte _ -> frameReturned
                      y -> branch conf.maxDepth (Expr.eqByte y (LitByte 0xef)) $ \case
                          True -> frameErrored
                          False -> frameReturned
                else
                   finishFrame (FrameReturned output)
            _ -> underrun

        OpDelegatecall -> {-# SCC "OpDelegatecall" #-}
          case stk of
            Args6 xGas xTo xInOffset xInSize xOutOffset xOutSize xs ->
              forceAddr xTo (const $ unexpectedSymArg "unable to determine a call target" [xTo]) $ \xTo' ->
                  case gasTryFrom xGas of
                    Left _ -> vmError IllegalOverflow
                    Right gas ->
                      -- NOTE: we don't update overrideCaller in this case because
                      -- forge-std doesn't. see: https://github.com/foundry-rs/foundry/pull/8863
                      delegateCall this gas xTo' self (Lit 0) xInOffset xInSize xOutOffset xOutSize xs unknownCode $
                        \_ -> touchAccount self
            _ -> underrun

        OpCreate2 -> {-# SCC "OpCreate2" #-} notStatic $
          case stk of
            Args4 xValue xOffset size xSalt' xs -> withInitCodeSize vm.block.maxCodeSize size $ \xSize ->
              forceConcrete xSalt' "CREATE2" $ \(xSalt) ->
                accessMemoryRange xOffset xSize $ burn (createCost fees xSize True) $ do
                  buf <- readMemory xOffset xSize
                  forceConcreteBuf buf "CREATE2" $
                    \initCode -> do
                      -- handle `prank`
                      let from' = fromMaybe self vm.state.prank.overrideCaller
                      resetCaller <- use (#state % #prank % #resetCaller)
                      when resetCaller $ assign (#state % #prank) noPrank

                      touchAddress from'

                      newAddr <- create2Address from' xSalt initCode
                      create from' xValue xs newAddr (ConcreteBuf initCode)
            _ -> underrun

        OpStaticcall -> {-# SCC "OpStaticcall" #-}
          case stk of
            Args6 xGas xTo xInOffset xInSize xOutOffset xOutSize xs ->
              forceAddr xTo (const expandingFallback) $ \xTo' -> case gasTryFrom xGas of
                Left _ -> vmError IllegalOverflow
                Right gas -> do
                  overrideC <- use $ #state % #prank % #overrideCaller
                  delegateCall this gas xTo' xTo' (Lit 0) xInOffset xInSize xOutOffset xOutSize xs (const fallback) $
                    \callee -> do
                      zoom (#state % #callEnv) $ do
                        assign #callvalue (Lit 0)
                        assign #caller $ fromMaybe self overrideC
                        assign #contract callee
                        assign #static True
                where
                  fallback = freshBufFallback xTo (Lit 0) xInOffset xInSize xOutOffset xOutSize False xs
                  -- without a target, delegateCall doesn't run to expand the memory
                  expandingFallback = accessMemoryRange xInOffset xInSize $ accessMemoryRange xOutOffset xOutSize fallback
            _ -> underrun

        OpSelfdestruct -> {-# SCC "OpSelfdestruct" #-}
          notStatic $
          case stk of
            [] -> underrun
            (Args1 xTo' _) -> forceAddr xTo' (unexpectedSymArgW "SELFDESTRUCT") $ \case
              beneficiary | beneficiary == self || isJust (maybeLitAddrSimp beneficiary) -> do
                warm <- accessAccountForGas beneficiary
                -- The base charge precedes any beneficiary read. A new
                -- leaf also pays for a write before drawing state gas.
                let cost = g_selfdestruct + if warm then 0 else g_cold_account_access
                burn cost $ readAccount beneficiary $ fetchAccount beneficiary $ \recipient -> do
                  let created = member self vm.tx.subState.createdContracts || isCreation this.code
                      sweep = do
                        when created (selfdestruct self)
                        touchAccount beneficiary
                        when (self /= beneficiary) $ do
                          modify' (recordTransfer self beneficiary this.balance)
                          #env % #contracts % ix beneficiary % #balance %= Expr.add this.balance
                          assign (#env % #contracts % ix self % #balance) (Lit 0)
                        doStop
                  if accountEmpty recipient
                  then branch conf.maxDepth (Expr.iszero this.balance) $ \zero ->
                    if zero then sweep else burn g_account_write $
                      chargeStateGas StateGas.newAccountCost sweep
                  else sweep
              a -> unexpectedSymArg "trying to self destruct to a symbolic address" [a]

        OpRevert -> {-# SCC "OpRevert" #-}
          case stk of
            Args2 xOffset xSize _ ->
              accessMemoryRange xOffset xSize $ do
                output <- readMemory xOffset xSize
                case vm.cheats.expectedRevert of
                  Just e | isNothing e.actualReverter ->
                    assign (#cheats % #expectedRevert) (Just e { actualReverter = Just self })
                  _ -> pure ()
                finishFrame (FrameReverted output)
            _ -> underrun

        OpInvalid -> {-# SCC "OpInvalid" #-} vmError $ UnrecognizedOpcode 0xfe
        OpUnknown xxx -> {-# SCC "OpUnknown" #-} vmError $ UnrecognizedOpcode xxx

-- | EIP-7708. Keep unresolved transfers conditional without forking
-- every symbolic call on zero value and address equality. Once inputs
-- are concrete, produce either no entry or a standard three-topic log.
resolveLog :: Expr Log -> [Expr Log]
resolveLog event@(TransferLog src dst amount)
  | src == dst = []
  | otherwise = case (src, dst, maybeLitWordSimp amount) of
      (_, _, Just 0) -> []
      (LitAddr a, LitAddr b, Just n) ->
        [LogEntry (WAddr (LitAddr systemAddress)) (ConcreteBuf (word256Bytes n))
          [Lit transferTopic, Lit (into a), Lit (into b)]]
      _ -> [event]
  where
    transferTopic = keccak' "Transfer(address,address,uint256)"
resolveLog event = [event]

-- The transfer itself pays for the log. It is not a LOG3 instruction.
recordTransfer :: Expr EAddr -> Expr EAddr -> Expr EWord -> VM t -> VM t
recordTransfer src dst amount =
  over #logs (resolveLog (TransferLog src dst amount) <>)

transfer :: (VMOps t, ?conf::Config) => Expr EAddr -> Expr EAddr -> Expr EWord -> EVM t ()
transfer _ _ (Lit 0) = pure ()
transfer src dst val = do
  sb <- preuse $ #env % #contracts % ix src % #balance
  db <- preuse $ #env % #contracts % ix dst % #balance
  case (sb, db) of
    -- both sender and recipient in state
    (Just srcBal, Just _) ->
      branch (?conf).maxDepth (Expr.gt val srcBal) $ \case
        True -> vmError $ BalanceTooLow val srcBal
        False -> do
          touchAccount src
          touchAccount dst
          modify' (recordTransfer src dst val)
          (#env % #contracts % ix src % #balance) %= (`Expr.sub` val)
          (#env % #contracts % ix dst % #balance) %= (`Expr.add` val)
    -- sender not in state
    (Nothing, Just _) -> do
      case src of
        LitAddr _ -> do
          touchAddress src
          transfer src dst val
        SymAddr _ -> unexpectedSymArg "Attempting to transfer eth from a symbolic address that is not present in the state" [src]
        GVar _ -> internalError "Unexpected GVar"
    -- recipient not in state
    (_ , Nothing) -> do
      case dst of
        LitAddr _ -> do
          touchAddress dst
          transfer src dst val
        SymAddr _ -> unexpectedSymArg "Attempting to transfer eth to a symbolic address that is not present in the state" [dst]
        GVar _ -> internalError "Unexpected GVar"

-- | The target and any designation have already been accessed. Buy
-- the recipient before forwarding gas and performing the final checks.
callChecks
  :: forall t. (?op :: Word8, ?conf :: Config, VMOps t)
  => Contract -> Gas t -> Expr EAddr -> Expr EWord -> [Operand t]
  -> (Word64 -> Gas t -> EVM t ()) -> EVM t ()
callChecks this xGas xContext xValue xs continue =
  use (#env % #contracts % at xContext) >>= \case
    Nothing | LitAddr _ <- xContext -> fetchAccount xContext $ \_ -> checks
    _ -> checks
  where
    checks = do
      vm <- get
      let mayCreate = ?op == 0xf1 && not (accountExists xContext vm)
          from = fromMaybe vm.state.callEnv.contract vm.state.prank.overrideCaller
      grantCall vm.block.schedule mayCreate xValue xGas $ \accountCharge grant -> do
        let abort err = do
              refundStateGas accountCharge
              assign' (#state % #stack) (literalWord 0 : xs)
              assign (#state % #returndata) mempty
              pushTrace $ ErrorTrace err
              next
            checkCallDepth
              | length vm.frames >= 1024 = abort CallDepthLimitReached
              | otherwise = continue accountCharge grant
        case xValue of
          Lit 0 -> checkCallDepth
          _ -> fetchAccount from $ \sender ->
            branch (?conf).maxDepth (Expr.gt xValue sender.balance) $ \case
              True -> abort (BalanceTooLow xValue this.balance)
              False -> checkCallDepth

precompiledContract
  :: (?conf :: Config, ?op :: Word8, VMOps t)
  => Contract
  -> Gas t
  -> Addr
  -> Addr
  -> Expr EWord
  -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord
  -> [Operand t]
  -> EVM t ()
precompiledContract this xGas precompileAddr recipient xValue inOffset inSize outOffset outSize xs
  = callChecks this xGas (LitAddr recipient) xValue xs $ \accountCharge gas' -> do
      -- a precompile call is the "next call" for a pending prank or expectRevert
      resetCaller <- use $ #state % #prank % #resetCaller
      when resetCaller $ assign (#state % #prank % #overrideCaller) Nothing
      executePrecompile precompileAddr gas' inOffset inSize outOffset outSize xs
      self <- use (#state % #callEnv % #contract)
      stk <- use (#state % #stack)
      vm <- get
      let expected = case vm.cheats.expectedRevert of
            Just e | length vm.frames + 1 == e.depth -> Just e
            _ -> Nothing
          setResult success out = do
            assign' (#state % #stack) (literalWord (if success then 1 else 0) : drop 1 stk)
            assign (#state % #returndata) out
            copyCallBytesToMemory out outSize outOffset
      case vm.result of
        Nothing -> case stk of
          Args1 x _ -> case (maybeLitWordSimp x, expected) of
            (Just 0, Nothing) -> refundStateGas accountCharge
            (Just 0, Just e) -> do
              refundStateGas accountCharge
              assign (#cheats % #expectedRevert) Nothing
              case matchExpectedRevert e mempty (LitAddr precompileAddr) of
                Match -> setResult True dummySuccessReturn
                Mismatch -> setResult False (assertionFailedBuf "expected revert did not match")
                Indeterminate reason -> unexpectedSymArg ("expectRevert: " <> reason) [x]
            (Just 1, Nothing) ->
              fetchAccount (LitAddr recipient) $ \_ ->
                transfer self (LitAddr recipient) xValue
            (Just 1, Just _) -> do
              refundStateGas accountCharge
              assign (#cheats % #expectedRevert) Nothing
              setResult False (assertionFailedBuf "expected call did not revert")
            _ -> unexpectedSymArg "unexpected return value from precompile" [x]
          _ -> underrun
        _ -> pure ()

executePrecompile
  :: (?op :: Word8, VMOps t)
  => Addr
  -> Gas t -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> [Operand t]
  -> EVM t ()
executePrecompile preCompileAddr gasCap inOffset inSize outOffset outSize xs  = do
  vm <- get
  input <- readMemory inOffset inSize
  let fees = vm.block.schedule
      cost = costOfPrecompile fees preCompileAddr input
      notImplemented = whenSymbolicElse
        (partial $ PrecompileMissing {pc = vm.state.pc, addr = vm.state.callEnv.contract, preAddr = preCompileAddr})
        (vmError $ NonexistentPrecompile preCompileAddr)
      precompileFail = burn' (subGas gasCap cost) $ do
                         assign' (#state % #stack) (literalWord 0 : xs)
                         assign (#state % #returndata) mempty
                         pushTrace $ ErrorTrace PrecompileFailure
                         next
      nativePrecompile name outputLength = case input of
        ConcreteBuf bytes ->
          case EVM.Precompiled.execute (fromIntegral preCompileAddr) bytes outputLength of
            Nothing -> precompileFail
            Just output -> do
              let result = ConcreteBuf output
              assign' (#state % #stack) (literalWord 1 : xs)
              assign (#state % #returndata) result
              copyCallBytesToMemory result outSize outOffset
              next
        -- A direct precompile call has no bytecode to look up an opcode in.
        _ -> partial $ UnexpectedSymbolicArg vm.state.pc vm.state.callEnv.contract name
               "symbolic precompile input" (wrap [input])
  if not (isPrecompileAddr' preCompileAddr) then notImplemented
  else if not (enoughGas cost gasCap) then
    burn' gasCap $ do
      assign' (#state % #stack) (literalWord 0 : xs)
      assign (#state % #returndata) mempty
      -- as for a call that runs out of gas, so traces show why it failed
      pushTrace $ ErrorTrace (OutOfGas (fromMaybe 0 (gasWord gasCap)) cost)
      next
  else burn cost $
    case preCompileAddr of
      -- ECRECOVER
      0x1 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "ECRECOVER" $ \input' -> do
          case EVM.Precompiled.execute 0x1 (truncpadlit 128 input') 32 of
            Nothing -> do
              -- return no output for invalid signature
              assign' (#state % #stack) (literalWord 1 : xs)
              assign (#state % #returndata) mempty
              next
            Just output -> do
              assign' (#state % #stack) (literalWord 1 : xs)
              assign (#state % #returndata) (ConcreteBuf output)
              copyCallBytesToMemory (ConcreteBuf output) outSize outOffset
              next

      -- SHA2-256
      0x2 ->
        forceConcreteBuf input "SHA2-256" $ \input' -> do
          let
            hash = sha256Buf input'
            sha256Buf x = ConcreteBuf $ BA.convert (Crypto.hash x :: Digest SHA256)
          assign' (#state % #stack) (literalWord 1 : xs)
          assign (#state % #returndata) hash
          copyCallBytesToMemory hash outSize outOffset
          next

      -- RIPEMD-160
      0x3 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "RIPEMD160" $ \input' -> do
          let
            padding = BS.pack $ replicate 12 0
            hash' = BA.convert (Crypto.hash input' :: Digest RIPEMD160)
            hash  = ConcreteBuf $ padding <> hash'
          assign' (#state % #stack) (literalWord 1 : xs)
          assign (#state % #returndata) hash
          copyCallBytesToMemory hash outSize outOffset
          next

      -- IDENTITY
      0x4 -> do
          assign' (#state % #stack) (literalWord 1 : xs)
          assign (#state % #returndata) input
          copyCallBytesToMemory input outSize outOffset
          next

      -- MODEXP
      0x5 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "MODEXP" $ \input' -> do
          let
            (lenb, lene, lenm) = parseModexpLength input'
            -- EIP-7823: ModExp upper bounds - each input limited to 1024 bytes (8192 bits)
            modexpLimit = 1024 :: W256
          if lenb > modexpLimit || lene > modexpLimit || lenm > modexpLimit
          then precompileFail  -- EIP-7823: fail and consume all gas if limits exceeded
          else do
            let
              output = ConcreteBuf $
                if isZero (96 + lenb + lene) lenm input'
                then truncpadlit (unsafeInto lenm) (asBE (0 :: Int))
                else
                  let
                    b = asInteger $ lazySlice 96 lenb input'
                    e = asInteger $ lazySlice (96 + lenb) lene input'
                    m = asInteger $ lazySlice (96 + lenb + lene) lenm input'
                  in
                    padLeft (unsafeInto lenm) (asBE (expFast b e m))
            assign' (#state % #stack) (literalWord 1 : xs)
            assign (#state % #returndata) output
            copyCallBytesToMemory output outSize outOffset
            next

      -- ECADD
      0x6 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "ECADD" $ \input' ->
          case EVM.Precompiled.execute 0x6 (truncpadlit 128 input') 64 of
            Nothing -> precompileFail
            Just output -> do
              let truncpaddedOutput = ConcreteBuf $ truncpadlit 64 output
              assign' (#state % #stack) (literalWord 1 : xs)
              assign (#state % #returndata) truncpaddedOutput
              copyCallBytesToMemory truncpaddedOutput outSize outOffset
              next

      -- ECMUL
      0x7 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "ECMUL" $ \input' ->
          case EVM.Precompiled.execute 0x7 (truncpadlit 96 input') 64 of
          Nothing -> precompileFail
          Just output -> do
            let truncpaddedOutput = ConcreteBuf $ truncpadlit 64 output
            assign' (#state % #stack) (literalWord 1 : xs)
            assign (#state % #returndata) truncpaddedOutput
            copyCallBytesToMemory truncpaddedOutput outSize outOffset
            next

      -- ECPAIRING
      0x8 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "ECPAIR" $ \input' ->
          case EVM.Precompiled.execute 0x8 input' 32 of
          Nothing -> precompileFail
          Just output -> do
            let truncpaddedOutput = ConcreteBuf $ truncpadlit 32 output
            assign' (#state % #stack) (literalWord 1 : xs)
            assign (#state % #returndata) truncpaddedOutput
            copyCallBytesToMemory truncpaddedOutput outSize outOffset
            next

      -- BLAKE2
      0x9 ->
        -- TODO: support symbolic variant
        forceConcreteBuf input "BLAKE2" $ \input' -> do
          case (BS.length input', 1 >= BS.last input') of
            (213, True) -> case EVM.Precompiled.execute 0x9 input' 64 of
              Just output -> do
                let truncpaddedOutput = ConcreteBuf $ truncpadlit 64 output
                assign' (#state % #stack) (literalWord 1 : xs)
                assign (#state % #returndata) truncpaddedOutput
                copyCallBytesToMemory truncpaddedOutput outSize outOffset
                next
              Nothing -> precompileFail
            _ -> precompileFail

      0x0a -> nativePrecompile "POINT_EVALUATION" 64
      0x0b -> nativePrecompile "BLS_G1ADD" 128
      0x0c -> nativePrecompile "BLS_G1MSM" 128
      0x0d -> nativePrecompile "BLS_G2ADD" 256
      0x0e -> nativePrecompile "BLS_G2MSM" 256
      0x0f -> nativePrecompile "BLS_PAIRING" 32
      0x10 -> nativePrecompile "BLS_MAP_FP_TO_G1" 128
      0x11 -> nativePrecompile "BLS_MAP_FP2_TO_G2" 256
      -- P256VERIFY (EIP-7951): invalid input is an empty success.
      0x100 ->
        let finish valid = do
              let output = if valid then ConcreteBuf (word256Bytes 1) else mempty
              assign' (#state % #stack) (literalWord 1 : xs)
              assign (#state % #returndata) output
              copyCallBytesToMemory output outSize outOffset
              next
        in case input of
          ConcreteBuf bytes -> finish (p256Verify bytes)
          _ | Lit n <- inSize, n /= 160 -> finish False
          _ -> partial $ UnexpectedSymbolicArg vm.state.pc vm.state.callEnv.contract
                 "P256VERIFY" "cannot verify symbolic input" [SomeExpr input]

      _ -> notImplemented

-- EIP-7951 supplies the digest itself, not a message to hash. isPointValid
-- checks canonical coordinates and the curve equation (excluding (0,0));
-- verifyDigest checks the scalar bounds, infinity and x modulo the order.
p256Verify :: ByteString -> Bool
p256Verify input =
  BS.length input == 160 && isPointValid curve point &&
    maybe False (ECDSA.verifyDigest (ECDSA.PublicKey curve point) sig) digest
  where
    curve = getCurveByName SEC_p256r1
    digest = Crypto.digestFromByteString (BS.take 32 input) :: Maybe (Digest SHA256)
    wordAt offset = into @Integer $ word $ BS.take 32 $ BS.drop offset input
    sig = ECDSA.Signature (wordAt 32) (wordAt 64)
    point = Point (wordAt 96) (wordAt 128)

truncpadlit :: Int -> ByteString -> ByteString
truncpadlit n xs = if m > n then BS.take n xs
                   else BS.append xs (BS.replicate (n - m) 0)
  where m = BS.length xs

lazySlice :: W256 -> W256 -> ByteString -> LS.ByteString
lazySlice offset size bs =
  let bs' = LS.take (unsafeInto size) (LS.drop (unsafeInto offset) (fromStrict bs))
  in bs' <> LS.replicate (unsafeInto size - LS.length bs') 0

parseModexpLength :: ByteString -> (W256, W256, W256)
parseModexpLength input =
  let lenb = word $ LS.toStrict $ lazySlice  0 32 input
      lene = word $ LS.toStrict $ lazySlice 32 32 input
      lenm = word $ LS.toStrict $ lazySlice 64 32 input
  in (lenb, lene, lenm)

--- checks if a range of ByteString bs starting at offset and length size is all zeros.
isZero :: W256 -> W256 -> ByteString -> Bool
isZero offset size bs =
  LS.all (== 0) $
    LS.take (unsafeInto size) $
      LS.drop (unsafeInto offset) $
        fromStrict bs

asInteger :: LS.ByteString -> Integer
asInteger xs = if xs == mempty then 0
  else 256 * asInteger (LS.init xs)
      + into (LS.last xs)

-- * Opcode helper actions

noop :: Monad m => m ()
noop = pure ()

pushTo :: MonadState s m => Lens s s [a] [a] -> a -> m ()
pushTo f x = f %= (x :)

pushToSequence :: MonadState s m => Setter s s (Seq a) (Seq a) -> a -> m ()
pushToSequence f x = f %= (Seq.|> x)

getCodeLocation :: VM t -> CodeLocation
getCodeLocation vm = (vm.state.callEnv.contract, vm.state.pc)

query :: Query t -> EVM t ()
query q = assign #result $ Just $ HandleEffect (Query q)

fork :: Maybe Int -> Int -> BranchContext -> EVM Symbolic ()
fork depthLimit exploreDepth forkContext = do
  if (isNothing depthLimit || (exploreDepth < fromJust depthLimit)) then do
    assign #result $ Just $ HandleEffect (Branch forkContext)
  else do
    vm <- get
    assign #result $ Just $ Unfinished (BranchTooDeep {pc = vm.state.pc, addr = vm.state.callEnv.contract})

fetchAccount :: VMOps t => Expr EAddr -> (Contract -> EVM t ()) -> EVM t ()
fetchAccount addr continue =
  let fallback = unexpectedSymArgW "trying to access a symbolic address that isn't already present in storage"
  in fetchAccountWithFallback addr fallback continue

-- | Construct RPC Query and halt execution until resolved
fetchAccountWithFallback :: VMOps t => Expr EAddr -> (Expr EAddr -> EVM t ()) -> (Contract -> EVM t ()) -> EVM t ()
fetchAccountWithFallback addr fallback continue =
  use (#env % #contracts % at addr) >>= \case
    Just c -> continue c
    Nothing -> case addr of
      SymAddr _ -> fallback addr
      LitAddr a -> do
        base <- use (#config % #baseState)
        assign (#result) . Just . HandleEffect . Query $
          PleaseFetchContract a base $ \c -> do
            assign (#env % #contracts % at addr) (Just c)
            assign #result Nothing
            continue c
      GVar _ -> internalError "Unexpected GVar"

accessConcreteStorage :: Expr Storage -> W256 -> W256
accessConcreteStorage storage slot' =
  case storage of
    (ConcreteStore m) -> fromMaybe 0 $ Map.lookup slot' m
    _ -> internalError "Storage must be concrete"

-- | An array's bounds check tells which writes to it cannot reach another slot
pathSlotLimits :: (?conf :: Config) => [Prop] -> Expr.SlotLimits
pathSlotLimits = Expr.slotLimits (fromIntegral ?conf.keccakDistance)

accessStorage :: forall t . (?conf :: Config, VMOps t, Typeable t) => Expr EAddr
  -> Expr EWord
  -> (Expr EWord -> EVM t ())
  -> EVM t ()
accessStorage addr slot continue = do
  limits <- pathSlotLimits <$> use #constraints
  let slotConc = Expr.concKeccakSimpExpr slot
      readSlot = Expr.readStorageWithin limits
  use (#env % #contracts % at addr) >>= \case
    Just c ->
      -- Try first without concretization. Then if we get a Just, with concretization
      -- if both give a Just, should we `continue`.
      -- --> This is because readStorage can do smart rewrites, but only in case
      --     the expression is of a particular format, which can be destroyed by simplification.
      --     However, without concretization, it may not find things that are actually in the storage
      case readSlot slot c.storage of
        Just x -> case readSlot slotConc c.storage of
          Just v@(Lit _) -> continue v
          Just _ | not c.external -> continue x
          _ -> rpcCall c slotConc
        Nothing -> rpcCall c slotConc
    Nothing ->
      fetchAccount addr $ \_ -> accessStorage addr slot continue
  where
      rpcCall c slotConc = fetchAccount addr $ \_ ->
        if c.external
        then forceConcreteAddr addr "cannot read storage from symbolic addresses via rpc" $ \addr' ->
          forceConcrete slotConc "cannot read symbolic slots via RPC" $ \slot' -> do
            use (#env % #contracts % at (LitAddr addr')) >>= \case
              Nothing -> internalError $ "contract addr " <> show addr' <> " marked external not found in cache"
              -- At this point, we know the contract is external and the underlying storage
              -- is concrete. Check if the slot has already been fetched
              Just contr -> if concStoreContains (Lit slot') contr.storage
                then continue $ readFetched slot' contr.storage
                else mkQuery addr' slot'
        else do
          -- Symbolic address that cannot be cajoled/solved into a concrete one
          -- We cannot query the underlying storage, as we don't know which one to query
          -- So we store and return 0, as it is the only sound option
          modifying (#env % #contracts % ix addr % #storage) (writeStorage slot (Lit 0))
          continue $ Lit 0
      mkQuery :: Addr -> W256 -> EVM t ()
      mkQuery a s = query $ PleaseFetchSlot a s $ \x -> do
        modifying (#env % #contracts % ix (LitAddr a) % #storage) (Expr.insertConcStoreBase s x)
        assign #result Nothing
        use (#env % #contracts % at (LitAddr a)) >>= \case
          Just c -> continue $ readFetched s c.storage
          Nothing -> internalError $ "contract addr " <> show a <> " vanished during slot fetch"
      -- Writes since the fork may store this slot under its unconcretized keccak, which only
      -- the original slot expression matches.
      readFetched :: W256 -> Expr Storage -> Expr EWord
      readFetched s st = case readStorage (Lit s) st of
        Just v@(Lit _) -> v
        _ -> Expr.readStorage' slot st

accessTStorage
  :: (?conf :: Config, VMOps t) => Expr EAddr
  -> Expr EWord
  -> (Expr EWord -> EVM t ())
  -> EVM t ()
accessTStorage addr slot continue = do
  limits <- pathSlotLimits <$> use #constraints
  let slotConc = Expr.concKeccakSimpExpr slot
      readSlot = Expr.readStorageWithin limits
  use (#env % #contracts % at addr) >>= \case
    Just c ->
      -- Try first without concretization. Then if we get a Just, with concretization
      -- See `accessStorage` for more details
      case readSlot slot c.tStorage of
        Just x -> case readSlot slotConc c.tStorage of
          Just _ -> continue x
          Nothing -> continue $ Lit 0
        Nothing -> continue $ Lit 0
    Nothing ->
      fetchAccount addr $ \_ ->
        accessTStorage addr slot continue

clearTStorages :: EVM t ()
clearTStorages = (#env % #contracts) %= fmap (\c -> c { tStorage = ConcreteStore mempty } :: Contract)

accountExists :: Expr EAddr -> VM t -> Bool
accountExists addr vm =
  case Map.lookup addr vm.env.contracts of
    Just c -> not (accountEmpty c)
    Nothing -> False

-- EIP 161
accountEmpty :: Contract -> Bool
accountEmpty c =
  codeEmpty c
  && c.nonce == (Just 0)
  -- a symbolic balance that simplifies to 0, e.g. after transferring x & 0, is 0 too;
  -- EXTCODEHASH handles one that stays symbolic
  && maybeLitWordSimp c.balance == Just 0

codeEmpty :: Contract -> Bool
codeEmpty c = case c.code of
  RuntimeCode (ConcreteRuntimeCode "") -> True
  RuntimeCode (SymbolicRuntimeCode b) -> null b
  _ -> False

-- Adds constraints such that two symbolic addresses cannot alias each other
-- and symbolic addresses cannot alias concrete addresses
addAliasConstraints :: EVM t ()
addAliasConstraints = do
  vm <- get
  let addrConstr = noClash $ Map.keys vm.env.contracts
  modifying #constraints ((++) addrConstr)
  where
    noClash addrs = [a ./= b | a <- addrs, b <- addrs, Expr.isSymAddr b, a < b]

-- * How to finalize a transaction
finalize :: VMOps t => EVM t ()
finalize = do
  let
    revertContracts  = use (#tx % #txReversion) >>= assign (#env % #contracts)
    revertSubstate   = do
      assign #logs []
      assign (#tx % #subState) (SubState mempty mempty mempty mempty mempty mempty)

  addAliasConstraints
  use #result >>= \case
    Just (VMFailure (Revert _)) -> do
      updateReservoir StateGas.restore
      revertContracts
      revertSubstate
    Just (VMFailure _) -> do
      -- finishFrame already charged the exceptional halt.
      revertContracts
      revertSubstate
    Just (VMSuccess output) -> do
      clearTStorages
      -- deposit the code from a creation tx
      creation <- use (#tx % #isCreate)
      createe  <- use (#state % #callEnv % #contract)
      createeContract <- preuse (#env % #contracts % ix createe)
      -- Check if this is a collision case (target has RuntimeCode instead of InitCode)
      let isCollision = creation && case createeContract of
            Just c -> case c.code of
              InitCode _ _ -> False
              RuntimeCode _ -> True   -- collision: existing contract has RuntimeCode
              UnknownCode _ -> internalError "cannot determine collision with unknown code"
            Nothing -> internalError "create transaction but no code found"
      -- For collision: burn all gas (failed CREATE consumes all gas)
      when isCollision $ do
        assign #result (Just (VMFailure AddressCollision))
        burnRemainingGas
        revertContracts
        revertSubstate
      -- Only replace code if this is a creation tx, the contract exists,
      -- and it has InitCode (not RuntimeCode from a collision)
      let shouldReplaceCode = creation && not isCollision
      when shouldReplaceCode $
        case output of
          ConcreteBuf bs -> replaceCode createe (RuntimeCode (ConcreteRuntimeCode bs))
          _ ->
            case Expr.toList output of
              Nothing -> unexpectedSymArg "runtime code cannot have an abstract length" [output]
              Just ops -> replaceCode createe (RuntimeCode (SymbolicRuntimeCode ops))
    _ ->
      internalError "Finalising an unfinished tx."

  -- compute and pay the refund to the caller and the
  -- corresponding payment to the miner
  system <- use (#tx % #isSystem)
  unless system $ do
    payRefunds
    use (#block % #coinbase) >>= touchAccount

    -- EIP-8246: clear code, nonce and storage after fee payment.
    -- A self-beneficiary, later transfers or a coinbase tip survive.
    -- System messages commit their writes but do not process the
    -- transaction's deletion list (EELS process_unchecked_system_transaction).
    destroyed <- use (#tx % #subState % #selfdestructs)
    let clear :: Contract -> Maybe Contract
        clear c
          | maybeLitWordSimp c.balance == Just 0 = Nothing
          | otherwise = Just (emptyContract & #balance .~ c.balance)
    modifying (#env % #contracts) $ \world ->
      foldl' (\acc addr -> Map.update clear addr acc) world destroyed
  -- A lookup can cache a missing account as an empty contract.
  -- Account liveness ignores storage, but a cache miss must not be
  -- confused with an RPC account or a test writing storage directly
  -- (e.g. forge-std's fail flag). Real writes still prune dead leaves.
  touchedAddresses <- use (#tx % #subState % #touchedAccounts)
  before <- use (#tx % #txReversion)
  let keep addr c = not (accountEmpty c) ||
        (addr `notElem` touchedAddresses &&
          (Map.member addr before || c.external || c.storage /= ConcreteStore mempty))
  modifying (#env % #contracts) (Map.filterWithKey keep)

-- | Loads the selected contract as the current contract to execute
loadContract :: Expr EAddr -> State (VM t) ()
loadContract target =
  preuse (#env % #contracts % ix target % #code) >>=
    \case
      Nothing ->
        internalError "Call target doesn't exist"
      Just targetCode -> do
        assign (#state % #code) targetCode
        modifying' (#state % #callEnv) $ \ctx -> ctx { contract = target, codeContract = target }

limitStack :: VMOps t => Int -> EVM (t :: VMType) () -> EVM t ()
limitStack n continue = do
  stk <- use (#state % #stack)
  if length stk + n > 1024
    then vmError StackLimitExceeded
    else continue

notStatic :: VMOps t => EVM t () -> EVM t ()
notStatic continue = do
  bad <- use (#state % #callEnv % #static)
  if bad
    then vmError StateChangeWhileStatic
    else continue

-- Ensures the account `addr` exists on the VM environment.
-- Useful when `addr` needs to e.g. keep a eth balance or
-- be the source of contract deployments via pranks
touchAddress :: VMOps t => Expr EAddr -> EVM t ()
touchAddress addr = do
  baseState <- use (#config % #baseState)
  let mkc = case baseState of
              AbstractBase -> unknownContract
              EmptyBase -> const emptyContract
  (#env % #contracts) %= (Map.insertWith (\_ e -> e) addr (mkc addr))

onlyDeployed :: forall t . (?conf :: Config, VMOps t, Typeable t) =>
  Expr EWord
  -> (Expr EWord -> EVM t ())
  -> (Expr EAddr -> EVM t ())
  -> EVM t ()
onlyDeployed addrExpr fallback continue = do
    vm <- get
    if not (?conf.onlyDeployed) then fallback addrExpr
    else case eqT @t @Symbolic of
      Just Refl -> do
        let deployedAddrs = map forceEAddrToEWord $ mapMaybe (codeMustExist vm) $ Map.keys vm.env.contracts
        fork (?conf.maxDepth) vm.exploration.exploreDepth $ PleaseRunAll deployedAddrs runAllPaths
      _ -> internalError "Unknown address in Concrete mode"
  where
    codeMustExist :: (VM t) -> Expr EAddr -> Maybe (Expr EAddr)
    codeMustExist vm addr = do
      contr <- Map.lookup addr vm.env.contracts
      case contr.code of
        RuntimeCode (ConcreteRuntimeCode _) -> Just addr
        _ -> Nothing
    runAllPaths val = do
        assign #result Nothing
        pushTo #constraints $ Expr.simplifyProp (Expr.and (Lit maxAddrWord) addrExpr .== val)
        continue (forceEWordToEAddr val)
    maxAddrWord = 2 ^ (160 :: Int) - 1

forceAddr :: forall t . (?conf :: Config, VMOps t, Typeable t) =>
  Expr EWord
  -> (Expr EWord -> EVM t ())
  -> (Expr EAddr -> EVM t ())
  -> EVM t ()
forceAddr addrExpr fallback continue = case wordToAddr addrExpr of
  Nothing -> manySolutions (?conf).maxDepth (?conf).maxWidth addrExpr 20 $ \case
    Just sol -> continue $ LitAddr (truncateToAddr sol)
    Nothing -> onlyDeployed addrExpr fallback continue
  Just c -> continue c


unexpectedSymArg :: (Typeable a, VMOps t) => String -> [Expr a] -> EVM t ()
unexpectedSymArg msg n = do
  pc <- use (#state % #pc)
  state <- use #state
  let opName = getOpName state
  partial $ UnexpectedSymbolicArg pc state.callEnv.contract opName msg (wrap n)

unexpectedSymArgW :: (Typeable a, VMOps t) => String -> Expr a -> EVM t ()
unexpectedSymArgW msg n = unexpectedSymArg msg [n]

unknownCode :: VMOps t => Expr EAddr -> EVM t ()
unknownCode n = unexpectedSymArg "call target has unknown code" [n]

-- | Overapproximates a call to unknown code with fresh results, defined as
-- functions of the call's inputs (see 'PCall'), so that calls with equal
-- inputs in the two programs of an equivalence check get equal results.
freshBufFallback :: (?conf :: Config, VMOps t, ?op :: Word8)
  => Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Bool -> [Operand t] -> EVM t ()
freshBufFallback target value inOffset inSize outOffset outSize changesState xs = do
  when changesState possibleStateCredit
  self <- use (#state % #callEnv % #contract)
  caller <- fromMaybe self <$> use (#state % #prank % #overrideCaller)
  callee <- use (#env % #contracts % at self)
  calldata <- readMemory inOffset inSize
  world <- use (#env % #callWorld)
  -- Reset caller if needed
  resetCaller <- use $ #state % #prank % #resetCaller
  when resetCaller $ assign (#state % #prank % #overrideCaller) Nothing
  freshVar <- use (#exploration % #freshVar)
  assign (#exploration % #freshVar) (freshVar + 1)
  let opName = pack $ show $ getOp ?op
  let freshVarExpr = Var (opName <> "-result-stack-fresh-" <> (pack . show) freshVar)
  modifying #constraints ((:) (PLEq freshVarExpr (Lit 1) ))
  let freshReturndataExpr = AbstractBuf (opName <> "-result-data-fresh-" <> (pack . show) freshVar)
  modifying #constraints ((:) (PLEq (bufLength freshReturndataExpr) (Lit (2 ^ ?conf.maxBufSize))))
  let worldAfter = if changesState then Just (Var (opName <> "-world-fresh-" <> (pack . show) freshVar)) else Nothing
      etherIn = Var (opName <> "-ether-fresh-" <> (pack . show) freshVar)
      inputs = CallInputs
        { world = world
        , callKind = Lit (into ?op)
        , target = target
        , callValue = value
        , callData = calldata
        , callDataLen = inSize
        , caller = caller
        , callerStorage = maybe (AbstractStore self Nothing) (.storage) callee
        , callerTStorage = maybe (AbstractStore self Nothing) (.tStorage) callee
        , callerBalance = maybe (Balance self) (.balance) callee
        , callGas = Lit 0
        }
  -- Every call of a path gets its own gas, so that a callee reading GAS can answer
  -- differently each time. The name has no "-fresh-", so rewriteFresh keeps it
  -- shared between A and B, where calls with the same inputs get the same gas.
  let inputsHash = inputs & show & Char8.pack & keccak'
  nth <- fromMaybe 0 <$> use (#env % #callCounts % at inputsHash)
  modifying (#env % #callCounts) (Map.insert inputsHash (nth + 1))
  let callGas = Var ("call-gas-" <> pack (show inputsHash) <> "-" <> pack (show nth))
      inputs' = inputs { callGas }
  modifying #constraints ((:) (PCall inputs' freshVarExpr freshReturndataExpr ((, etherIn) <$> worldAfter)))
  mapM_ (assign (#env % #callWorld)) worldAfter
  -- the callee gets the value if the call succeeds, and can send the caller ether
  -- without running the caller's code, e.g. by self-destructing
  when changesState $ do
    let moved = Expr.mul value freshVarExpr
    paid <- maybe (Balance caller) (.balance) <$> preuse (#env % #contracts % ix caller)
    let left = Expr.sub paid moved
    modifying #constraints ((:) (PLEq etherIn (Expr.sub (Lit maxBound) left)))
    -- a call with more value than the caller has fails before reaching the callee
    when (value /= Lit 0) $ modifying #constraints ((:) (PImpl (PGT value paid)
      (PAnd (PEq freshVarExpr (Lit 0)) (PEq (bufLength freshReturndataExpr) (Lit 0)))))
    assign (#env % #contracts % ix caller % #balance) (Expr.add left etherIn)
    case wordToAddr target of
      Just a | a /= caller -> modifying (#env % #contracts % ix a % #balance) (Expr.add moved)
      _ -> pure ()
  assign (#state % #returndata) freshReturndataExpr
  writeCallOutput freshReturndataExpr outSize outOffset
  next >> assign' (#state % #stack) (fromExprWord freshVarExpr : xs)

-- | Writes the first @min(outSize, length output)@ bytes of a call's output to
-- memory, keeping the rest of the region, like 'copyCallBytesToMemory'. The length
-- of a fresh output is symbolic, and the SMT encoding can't copy a region of
-- symbolic size, so each word is merged instead: bytes of a buffer past its
-- length read as zero, so the output only needs masking where the old memory stays.
writeCallOutput :: VMOps t => Expr Buf -> Expr EWord -> Expr EWord -> EVM t ()
writeCallOutput output outSize outOffset = case outSize of
  Lit n | n <= 1024 -> flip mapM_ (takeWhile (< n) [0, 32 ..]) $ \k -> do
    let size = Prelude.min 32 (n - k)
        off = Expr.add outOffset (Lit k)
        len = bufLength output
        fromOutput = Expr.min (Lit size) (ITE (Expr.lt len (Lit k)) (Lit 0) (Expr.sub len (Lit k)))
        keep = SHR (Expr.mul (Lit 8) fromOutput) (Lit maxBound)
    old <- Expr.readWord (Lit 0) <$> readMemory off (Lit 32)
    let merged = Or (And (Not keep) (Expr.readWord (Lit k) output)) (And keep old)
    copyBytesToMemory (WriteWord (Lit 0) merged mempty) (Lit size) (Lit 0) off
  _ -> copyCallBytesToMemory output outSize outOffset

freshVarFallback:: (VMOps t, ?op :: Word8) => [Operand t] -> Expr a -> EVM t ()
freshVarFallback xs _ = do
  -- Reset caller if needed
  resetCaller <- use $ #state % #prank % #resetCaller
  when resetCaller $ assign (#state % #prank % #overrideCaller) Nothing
  -- overapproximate by returning a symbolic value
  freshVar <- use (#exploration % #freshVar)
  assign (#exploration % #freshVar) (freshVar + 1)
  let opName = pack $ show $ getOp ?op
  let freshVarExpr = Var (opName <> "-result-stack-fresh-" <> (pack . show) freshVar)
  next >> assign' (#state % #stack) (fromExprWord freshVarExpr : xs)

-- | A symbolic JUMPI whose condition is decided by a subterm with few possible
-- values, e.g. a loop counter compared against a length that the path
-- conditions bound. If all values agree, no solver call is needed. At a loop
-- head it forks on each value, so the rest of the loop runs concretely instead
-- of asking the solver once per iteration.
branchBounded :: Config -> Expr EWord -> (Bool -> EVM Symbolic ()) -> EVM Symbolic ()
branchBounded conf cond continue = do
  pathconds <- use #constraints
  loc <- codeloc
  seen <- use (#exploration % #iterations % at loc)
  case Expr.enumerateViaSmallSubterm conf.maxWidth pathconds cond of
    Just (_, [(v, _)]) -> branch conf.maxDepth (Lit v) continue
    Just (atoms, groups) | isJust seen ->
      forkOnSubterm conf.maxDepth atoms [(v, [ks]) | (v, kss) <- groups, ks <- kss] $ \v ->
        branch conf.maxDepth (Lit v) continue
    _ -> branch conf.maxDepth cond continue

-- | Forks into one path per group, constraining @atoms@ to one of that group's assignments.
forkOnSubterm :: Maybe Int -> [Expr EWord] -> [(W256, [[W256]])] -> (W256 -> EVM Symbolic ()) -> EVM Symbolic ()
forkOnSubterm maxDepth atoms groups continue = do
  pathconds <- use #constraints
  vm <- get
  let caseProp kss = Expr.simplifyProp $ foldr1 POr [foldr1 PAnd (zipWith (\a k -> a .== Lit k) atoms ks) | ks <- kss]
      feasible = [ (v, p) | (v, ks) <- groups, let p = caseProp ks
                 , Expr.simplifyProps (p : pathconds) /= [PBool False] ]
      runCase (v, p) = do
        assign #result Nothing
        pushTo #constraints p
        continue v
  case feasible of
    [] -> finishAllFramesAndStop
    [c] -> runCase c
    _ -> fork maxDepth vm.exploration.exploreDepth $ PleaseRunAll (map Lit [0 .. fromIntegral (length feasible) - 1]) $ \case
      Lit i -> runCase (feasible !! fromIntegral i)
      _ -> internalError "forkOnSubterm: unexpected case index"

-- Symbolic solutions cover the low bytes only. Split off targets
-- above that range before narrowing, including for an untaken JUMPI.
-- EIP-7954 initcode can have valid destinations beyond 0xffff. Raw
-- bytecode supplied outside the protocol can be even larger.
withJumpTargetInRange :: VMOps t => Config -> Expr EWord -> EVM t () -> (Int -> EVM t ()) -> EVM t ()
withJumpTargetInRange conf x outOfRange inRange = do
  code <- use (#state % #code)
  let width = case code of
        InitCode _ suffix | suffix /= ConcreteBuf "" -> 32
        _ | opslen code <= 0x10000 -> 2
          | opslen code <= 0x1000000 -> 3
          | otherwise -> 32
  case maybeLitWordSimp x of
    Just _ -> inRange width
    Nothing | width == 32 -> inRange width
            | otherwise -> branch conf.maxDepth (Expr.lt x (Lit (256 ^ width))) $ \case
                True -> inRange width
                False -> outOfRange

forceConcrete :: (?conf :: Config, VMOps t) => Expr EWord -> String -> (W256 -> EVM t ()) -> EVM t ()
forceConcrete n = forceConcreteLimitSz n 32

forceConcreteLimitSz :: (?conf :: Config, VMOps t) => Expr EWord -> Int -> String -> (W256 -> EVM t ()) -> EVM t ()
forceConcreteLimitSz n bytes msg continue = case maybeLitWordSimp n of
  Nothing -> manySolutions (?conf).maxDepth (?conf).maxWidth n bytes $ maybe fallback continue
  Just c -> continue c
  where fallback = unexpectedSymArg msg [n]

forceConcreteAddr :: (?conf :: Config, VMOps t) => Expr EAddr -> String -> (Addr -> EVM t ()) -> EVM t ()
forceConcreteAddr n msg continue = case maybeLitAddrSimp n of
  Nothing -> manySolutions (?conf).maxDepth (?conf).maxWidth (WAddr n) 20 $ maybe fallback $ \c -> continue (truncateToAddr c)
  Just c -> continue c
  where fallback = unexpectedSymArg msg [n]

-- | A symbolic prank address (e.g. picked from an actor list by a symbolic index)
-- is split into one branch per possible concrete value
prankAddr :: (?conf :: Config, VMOps t) => Expr EWord -> String -> (Expr EAddr -> EVM t ()) -> EVM t ()
prankAddr addr msg continue = case wordToAddr addr of
  Just a -> continue a
  Nothing -> forceConcreteLimitSz addr 20 msg (continue . LitAddr . truncateToAddr)

forceConcreteAddr2 :: VMOps t => (Expr EAddr, Expr EAddr) -> String -> ((Addr, Addr) -> EVM t ()) -> EVM t ()
forceConcreteAddr2 (n,m) msg continue = case (maybeLitAddrSimp n, maybeLitAddrSimp m) of
  (Just c, Just d) -> continue (c,d)
  _ -> unexpectedSymArg msg [n, m]

forceConcrete2 :: VMOps t => (Expr EWord, Expr EWord) -> String -> ((W256, W256) -> EVM t ()) -> EVM t ()
forceConcrete2 (n,m) msg continue = case (maybeLitWordSimp n, maybeLitWordSimp m) of
  (Just c, Just d) -> continue (c, d)
  _ -> unexpectedSymArg msg [n, m]

forceConcreteBuf :: VMOps t => Expr Buf -> String -> (ByteString -> EVM t ()) -> EVM t ()
forceConcreteBuf (ConcreteBuf b) _ continue = continue b
forceConcreteBuf b msg _ = unexpectedSymArg msg [b]

-- * Substate manipulation
refund :: Word64 -> EVM t ()
refund n = do
  self <- use (#state % #callEnv % #contract)
  pushTo (#tx % #subState % #refunds) (self, n)

unRefund :: Word64 -> EVM t ()
unRefund n = do
  self <- use (#state % #callEnv % #contract)
  refs <- use (#tx % #subState % #refunds)
  assign (#tx % #subState % #refunds) (delete (self, n) refs)

touchAccount :: Expr EAddr -> EVM t ()
touchAccount = pushTo ((#tx % #subState) % #touchedAccounts)

selfdestruct :: Expr EAddr -> EVM t ()
selfdestruct = pushTo ((#tx % #subState) % #selfdestructs)

-- | EIP-7928: do not infer reads from account warmth or cached data.
-- Register only after the independent gas gate. These sets are outside
-- the rollback snapshot and do not include implicit access-list entries.
readAccount :: VMOps t => Expr EAddr -> EVM t () -> EVM t ()
readAccount addr action = do
  whenSymbolicElse noop $ modifying' (#tx % #accountReads) (insert addr)
  action

-- | EIP-8038: only EXTCODESIZE and EXTCODECOPY pay for a second read.
accessAndBurn :: VMOps t => Expr EAddr -> Word64 -> EVM t () -> EVM t ()
accessAndBurn x extra cont = do
  FeeSchedule {..} <- use (#block % #schedule)
  acc <- accessAccountForGas x
  let cost = if acc then g_warm_storage_read else g_cold_account_access
  burn (cost + extra) $ readAccount x cont

-- | returns a wrapped boolean- if true, this address has been touched before in the txn (warm gas cost as in EIP 2929)
-- otherwise cold
accessAccountForGas :: Expr EAddr -> EVM t Bool
accessAccountForGas addr = do
  accessedAddrs <- use (#tx % #subState % #accessedAddresses)
  let accessed = member addr accessedAddrs
  assign (#tx % #subState % #accessedAddresses) (insert addr accessedAddrs)
  pure accessed

-- | SLOAD and SSTORE both pay exactly one access, even on no-op writes.
burnStorageAccess :: VMOps t => Expr EAddr -> W256 -> EVM t () -> EVM t ()
burnStorageAccess addr key continue = do
  FeeSchedule {..} <- gets (.block.schedule)
  keys <- use (#tx % #subState % #accessedStorageKeys)
  let warm = member (addr, key) keys
  burn (if warm then g_warm_storage_read else g_cold_sload) $ do
    modifying' (#tx % #slotReads) (insert (addr, key))
    unless warm $ assign (#tx % #subState % #accessedStorageKeys) (insert (addr, key) keys)
    continue

-- | Only a possible nonzero-to-zero write to an originally zero slot
-- can replenish GAS. Unknown values need not be concretized or fetched.
mayRefundStorageGas :: Contract -> Expr EWord -> Expr EWord -> Bool
mayRefundStorageGas c slot new =
  let current = Expr.readStorage' slot c.storage
      original = Expr.readStorage' slot c.origStorage
      mayBeZero = maybe True (== 0) . maybeLitWordSimp
  in mayBeZero new && current /= Lit 0 && current /= new
     && current /= original && mayBeZero original

-- * Cheat codes

-- The cheat code is 7109709ecfa91a80626ff3989d68f67f5b1dd12d.
-- Call this address using one of the cheatActions below to do
-- special things, e.g. changing the block timestamp. Beware that
-- these are necessarily hevm specific.
cheatCode :: Expr EAddr
cheatCode = LitAddr $ unsafeInto (keccak' "hevm cheat code")

-- | The address used by Foundry/Hardhat console.log
-- 0x000000000000000000636F6e736F6c652e6c6f67 (ASCII "console.log")
consoleAddr :: Expr EAddr
consoleAddr = LitAddr 0x000000000000000000636F6e736F6c652e6c6f67

cheat
  :: forall t . (?conf :: Config, ?op :: Word8, VMOps t, Typeable t)
  => Gas t -> (Expr EWord, Expr EWord) -> (Expr EWord, Expr EWord) -> [Operand t]
  -> EVM t ()
cheat requested (inOffset, inSize) (outOffset, outSize) xs = do
  vm <- get
  input <- readMemory (Expr.add inOffset (Lit 4)) (Expr.sub inSize (Lit 4))
  calldata <- readMemory inOffset inSize
  abi <- readBytes 4 (Lit 0) <$> readMemory inOffset (Lit 4)
  let newContext = CallContext cheatCode cheatCode outOffset outSize (Lit 0) (maybeLitWordSimp abi) calldata vm.env.contracts vm.tx.subState

  pushTrace $ FrameTrace newContext
  next
  available <- use (#state % #gas)
  let allowance = capCallGas available requested
  forwardGas allowance $ do
    vm1 <- get
    pushTo #frames $ Frame
      { state = vm1.state { stack = xs }
      , accountCharge = 0
      , context = newContext
      , logs = vm1.logs
      , iterations = vm1.exploration.iterations
      }
    assign (#state % #gas) allowance
    assign (#state % #reservoir) (StateGas.child vm1.state.reservoir)
    assign (#exploration % #iterations) mempty
    case maybeLitWordSimp abi of
      -- 4-byte function selector
      Nothing -> manySolutions (?conf).maxDepth (?conf).maxWidth abi 4 $ \case
        Just concAbi -> runCheat concAbi input
        Nothing -> unexpectedSymArg "symbolic cheatcode selector" [abi]
      Just concAbi -> runCheat concAbi input
  where
    runCheat :: W256 -> Expr 'Buf -> EVM t ()
    runCheat abi input =  do
      let abi' = unsafeInto abi
      case Map.lookup abi' cheatActions of
        Nothing -> do
          vm <- get
          whenSymbolicElse (partial $ CheatCodeMissing vm.state.pc vm.state.callEnv.contract abi') (vmError $ BadCheatCode "Cannot understand cheatcode." abi')
        Just action -> action input

type CheatAction t = Expr Buf -> EVM t ()

cheatActions :: (?conf :: Config, VMOps t, Typeable t) => Map FunctionSelector (CheatAction t)
cheatActions = Map.fromList
  [ action "ffi(string[])" $
      \sig input -> do
        vm <- get
        if vm.config.allowFFI then
          case decodeBuf [AbiArrayDynamicType AbiStringType] input of
            (CAbi valsArr,"") -> case valsArr of
              [AbiArrayDynamic AbiStringType strsV] ->
                let
                  cmd = fmap
                          (\case
                            (AbiString a) -> toString a
                            _ -> "")
                          (V.toList strsV)
                  cont bs = continueOnce $ do
                    frameReturnBuf bs
                in query (PleaseDoFFI cmd vm.cheats.osEnv cont)
              _ -> vmError (BadCheatCode "ffi(string[]) decoding of string failed" sig)
            _ -> vmError (BadCheatCode "ffi(string[]) parameter decoding failed" sig)
        else vmError $ BadCheatCode "ffi disabled: run again with --ffi if you want to allow tests to call external scripts" sig

  , action "warp(uint256)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [x]  -> do
          assign (#block % #timestamp) x
          doStop
        _ -> vmError (BadCheatCode "warp(uint256) parameter decoding failed" sig)

  , action "deal(address,uint256)" $
      \sig input -> case decodeStaticArgs 0 2 input of
        [a, amt] ->
          forceAddr a (unexpectedSymArgW "vm.deal: cannot decode target into an address") $ \usr ->
            fetchAccount usr $ \_ -> do
              assign (#env % #contracts % ix usr % #balance) amt
              doStop
        _ -> vmError (BadCheatCode "deal(address,uint256) parameter decoding failed" sig)

  , action "assume(bool)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [c] -> do
          whenSymbolicElse (modifying #constraints ((:) (PEq (Lit 1) c)) >> doStop) $ do
            case c of
              Lit v -> if (v == 0) then (terminateVMWithError AssumeCheatFailed) else doStop
              _ -> internalError "Symbolic value encountered in concrete mode"
        _ -> vmError (BadCheatCode "assume(bool) parameter decoding failed." sig)

  , action "roll(uint256)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [x] -> do
          assign (#block % #number) x
          doStop
        _ -> vmError (BadCheatCode "roll(uint256) parameter decoding failed" sig)

  , action "store(address,bytes32,bytes32)" $
      \sig input -> case decodeStaticArgs 0 3 input of
        [a, slot, new] -> case wordToAddr a of
          Just a'@(LitAddr _) -> fetchAccount a' $ \_ -> do
            modifying (#env % #contracts % ix a' % #storage) (writeStorage slot new)
            doStop
          _ -> vmError (BadCheatCode "store(address,bytes32,bytes32) issue, address provided may not be an address?" sig)
        _ -> vmError (BadCheatCode "store(address,bytes32,bytes32) parameter decoding failed" sig)

  , action "setArbitraryStorage(address)" arbitraryStorageH
  , action "enableSymbolicStorage(address)" arbitraryStorageH
  , action "randomUint()" $ \_ _ -> randomWord (Lit 0) (Lit maxBound)
  , action "randomUint(uint256,uint256)" $ \sig input -> case decodeStaticArgs 0 2 input of
      [lower, upper] -> branch (?conf).maxDepth (Expr.gt lower upper) $ \case
        True -> frameRevert "randomUint: minimum exceeds maximum"
        False -> randomWord lower upper
      _ -> vmError (BadCheatCode "randomUint: invalid range arguments" sig)
  , action "randomUint(uint256)" $ \sig input -> case decodeStaticArgs 0 1 input of
      [bits] -> branch (?conf).maxDepth (Expr.gt bits (Lit 256)) $ \case
        True -> frameRevert "randomUint: bit width exceeds 256"
        False -> randomWord (Lit 0) (Expr.sub (Expr.shl bits (Lit 1)) (Lit 1))
      _ -> vmError (BadCheatCode "randomUint: invalid bit width argument" sig)

  , action "load(address,bytes32)" $
      \sig input -> case decodeStaticArgs 0 2 input of
        [a, slot] -> case wordToAddr a of
          Just a'@(LitAddr _) -> fetchAccount a' $ \_ ->
            accessStorage a' slot $ \res -> do
              let buf = writeWord (Lit 0) res (ConcreteBuf "")
              frameReturnExpr buf -- TODO reivew
          _ -> vmError (BadCheatCode "load(address,bytes32) issue, maybe the address provided is not correct?" sig)
        _ -> vmError (BadCheatCode "load(address,bytes32) parameter decoding failed" sig)

  , action "sign(uint256,bytes32)" $
      \sig input -> case decodeStaticArgs 0 2 input of
        [sk, hash] ->
          forceConcrete2 (sk, hash) "cannot sign symbolic data" $ \(sk', hash') -> do
            let (v,r,s) = EVM.Sign.sign hash' (into sk')
                result = AbiTuple $
                  V.fromList
                    [ AbiUInt 8 $ into v
                    , AbiBytes 32 (word256Bytes r)
                    , AbiBytes 32 (word256Bytes s)
                    ]
            frameReturn result -- TODO ??
        _ -> vmError (BadCheatCode "sign(uint256,bytes32) parameter decoding failed" sig)

  , action "addr(uint256)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [sk] -> forceConcrete sk "cannot derive address for a symbolic key" $ \sk' -> do
          case EVM.Sign.deriveAddr $ into sk' of
            Nothing -> vmError (BadCheatCode "addr(uint256) could not derive address" sig)
            Just address -> do frameReturnBuf $ word256Bytes (into address) -- TODO ??
        _ -> vmError (BadCheatCode "addr(uint256) parameter decoding failed" sig)

  , action "prank(address)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [addr]  -> prankAddr addr "prank(address), could not decode address provided" $ \a -> do
          doStop
          assign (#state % #prank) (PrankState (Just a) True)
        _ -> vmError (BadCheatCode "prank(address) parameter decoding failed" sig)

  , action "startPrank(address)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [addr]  -> prankAddr addr "startPrank(address), could not decode address provided" $ \a -> do
          doStop
          assign (#state % #prank) (PrankState (Just a) False)
        _ -> vmError (BadCheatCode "startPrank(address) parameter decoding failed" sig)

  , action "stopPrank()" $
      \_ _ -> do
        doStop
        assign (#state % #prank) noPrank

  , action "createFork(string)" $
      \sig input -> case decodeBuf [AbiStringType] input of
        (CAbi valsArr,"") -> case valsArr of
          [AbiString bytes] -> do
            forkId <- length <$> gets (.cheats.forks)
            let urlOrAlias = Char8.unpack bytes
            modify' $ \vm -> vm
              { cheats = vm.cheats { forks = vm.cheats.forks Seq.|> ForkState vm.env vm.block vm.exploration.pathsVisited urlOrAlias } }
            frameReturn $ AbiUInt 256 (fromIntegral forkId)
          _ -> vmError (BadCheatCode "createFork(string) string provided may be incorrect?" sig)
        _ -> vmError (BadCheatCode "createFork(string) parameter decoding failed" sig)

  , action "selectFork(uint256)" $
      \sig input -> case decodeStaticArgs 0 1 input of
        [forkId] ->
          forceConcrete forkId "forkId of 'selectFork' must be concrete" $ \(fromIntegral -> forkId') -> do
            saved <- Seq.lookup forkId' <$> gets (.cheats.forks)
            case saved of
              Just forkState -> do
                vm <- get
                let contractAddr = vm.state.callEnv.contract
                let callerAddr = vm.state.callEnv.caller
                fetchAccount contractAddr $ \contractAcct -> fetchAccount callerAddr $ \callerAcct -> do
                  let
                    -- the current contract is persisted across forks
                    newContracts = Map.insert callerAddr callerAcct $
                                   Map.insert contractAddr contractAcct forkState.env.contracts
                    newEnv = (forkState.env :: Env) { contracts = newContracts }

                  when (vm.cheats.currentFork /= forkId') $ do
                    modify' $ \vm' -> vm'
                      { env = newEnv
                      , block = forkState.block
                      , cheats = vm'.cheats
                          { forks = Seq.adjust' (\state -> (state :: ForkState)
                              { env = vm.env, block = vm.block, pathsVisited = vm.exploration.pathsVisited }
                            ) vm.cheats.currentFork vm.cheats.forks
                          , currentFork = forkId'
                          }
                      }
                  doStop
              Nothing ->
                frameRevert $ "assertion failed: selectFork: fork " <> Char8.pack (show forkId') <> " does not exist"
        _ -> vmError (BadCheatCode "selectFork(uint256) parameter decoding failed" sig)

  , action "activeFork()" $
      \_ _ -> do
        vm <- get
        frameReturn $ AbiUInt 256 (fromIntegral vm.cheats.currentFork)

  , action "label(address,string)" $
      \sig input -> case decodeBuf [AbiAddressType, AbiStringType] input of
        (CAbi valsArr,"") -> case valsArr of
          [AbiAddress addr, AbiString label] -> do
            #labels %= Map.insert addr (decodeUtf8With lenientDecode label)
            doStop
          _ -> vmError (BadCheatCode "label(address,string) address decoding failed" sig)
        _ -> vmError (BadCheatCode "label(address,string) parameter decoding failed" sig)

  , action "setEnv(string,string)" $
      \sig input -> case decodeBuf [AbiStringType, AbiStringType] input of
        (CAbi valsArr,"") -> case valsArr of
          [AbiString variable, AbiString value] -> do
            let (varStr, varVal) = (toString variable, toString value)
            (#cheats % #osEnv) %= Map.insert varStr varVal
            doStop
          _ -> vmError (BadCheatCode "setEnv(string,string) address decoding failed" sig)
        _ -> vmError (BadCheatCode "setEnv(string,string) parameter decoding failed" sig)

  , action "etch(address,bytes)" $
      \sig input ->  case decodeBuf [AbiAddressType, AbiBytesDynamicType] input of
        (CAbi [AbiAddress addr, AbiBytesDynamic bytes],"") -> fetchAccount (LitAddr addr) $ \_ -> do
            replaceCodeEtch (LitAddr addr) (RuntimeCode (ConcreteRuntimeCode bytes))
            doStop
        _ -> vmError (BadCheatCode "etch(address,bytes) address decoding failed" sig)

  , action "expectRevert()" $
      \_ _ -> setExpectedRevert Nothing False Nothing

  , action "expectRevert(bytes)" $
      \sig input -> do
        internal <- use (#config % #allowInternalExpectRevert)
        case decodeBuf [AbiBytesDynamicType] input of
          (CAbi [AbiBytesDynamic bs],"") ->
            setExpectedRevert (Just (ConcreteBuf bs)) False Nothing
          -- A custom error may carry symbolic arguments in a concrete ABI envelope.
          _ | internal
            , Just 32 <- maybeLitWordSimp (readWord (Lit 0) input)
            , Just n <- maybeLitWordSimp (readWord (Lit 32) input)
            , n <= 4096
            , Just len <- maybeLitWordSimp (bufLength input)
            , len == 64 + 32 * ((n + 31) `div` 32) ->
              setExpectedRevert (Just (copySlice (Lit 64) (Lit 0) (Lit n) input mempty)) False Nothing
          _ -> vmError (BadCheatCode "expectRevert(bytes) parameter decoding failed" sig)

  , action "expectRevert(bytes4)" $
      \sig input -> case decodeBuf [AbiBytesType 4] input of
        (CAbi [AbiBytes 4 bs],"") ->
          setExpectedRevert (Just (ConcreteBuf bs)) False Nothing
        _ -> vmError (BadCheatCode "expectRevert(bytes4) parameter decoding failed" sig)

  , action "expectRevert(address)" $
      \sig input -> case decodeBuf [AbiAddressType] input of
        (CAbi [AbiAddress addr],"") ->
          setExpectedRevert Nothing False (Just (LitAddr addr))
        _ -> vmError (BadCheatCode "expectRevert(address) parameter decoding failed" sig)

  , action "expectRevert(bytes4,address)" $
      \sig input -> case decodeBuf [AbiBytesType 4, AbiAddressType] input of
        (CAbi [AbiBytes 4 bs, AbiAddress addr],"") ->
          setExpectedRevert (Just (ConcreteBuf bs)) False (Just (LitAddr addr))
        _ -> vmError (BadCheatCode "expectRevert(bytes4,address) parameter decoding failed" sig)

  , action "expectRevert(bytes,address)" $
      \sig input -> case decodeBuf [AbiBytesDynamicType, AbiAddressType] input of
        (CAbi [AbiBytesDynamic bs, AbiAddress addr],"") ->
          setExpectedRevert (Just (ConcreteBuf bs)) False (Just (LitAddr addr))
        _ -> vmError (BadCheatCode "expectRevert(bytes,address) parameter decoding failed" sig)

  , action "expectPartialRevert(bytes4)" $
      \sig input -> case decodeBuf [AbiBytesType 4] input of
        (CAbi [AbiBytes 4 bs],"") ->
          setExpectedRevert (Just (ConcreteBuf bs)) True Nothing
        _ -> vmError (BadCheatCode "expectPartialRevert(bytes4) parameter decoding failed" sig)

  , action "expectPartialRevert(bytes4,address)" $
      \sig input -> case decodeBuf [AbiBytesType 4, AbiAddressType] input of
        (CAbi [AbiBytes 4 bs, AbiAddress addr],"") ->
          setExpectedRevert (Just (ConcreteBuf bs)) True (Just (LitAddr addr))
        _ -> vmError (BadCheatCode "expectPartialRevert(bytes4,address) parameter decoding failed" sig)

  -- Single-value environment read cheat actions
  , $(envReadSingleCheat "envBool(string)") AbiBool stringToBool
  , $(envReadSingleCheat "envUint(string)") (AbiUInt 256) stringToWord256
  , $(envReadSingleCheat "envInt(string)") (AbiInt 256) stringToInt256
  , $(envReadSingleCheat "envAddress(string)") AbiAddress stringToAddress
  , $(envReadSingleCheat "envBytes32(string)") (AbiBytes 32) stringToBytes32
  , $(envReadSingleCheat "envString(string)") (\x -> AbiTuple $ V.fromList [AbiString x]) stringToByteString
  , $(envReadSingleCheat "envBytes(string)") (\x -> AbiTuple $ V.fromList [AbiBytesDynamic x]) stringHexToByteString

  -- Multi-value environment read cheat actions
  , $(envReadMultipleCheat "envBool(string,string)" AbiBoolType) stringToBool
  , $(envReadMultipleCheat "envUint(string,string)" $ AbiUIntType 256) stringToWord256
  , $(envReadMultipleCheat "envInt(string,string)" $ AbiIntType 256) stringToInt256
  , $(envReadMultipleCheat "envAddress(string,string)" AbiAddressType) stringToAddress
  , $(envReadMultipleCheat "envBytes32(string,string)" $ AbiBytesType 32) stringToBytes32
  , $(envReadMultipleCheat "envString(string,string)" AbiStringType) stringToByteString
  , $(envReadMultipleCheat "envBytes(string,string)" AbiBytesDynamicType) stringHexToByteString
  , action "assertTrue(bool)" $ assertTrue
  , action "assertFalse(bool)" $ assertFalse
  , action "assertEq(bool,bool)"       $ assertEq AbiBoolType
  , action "assertEq(uint256,uint256)" $ assertEq (AbiUIntType 256)
  , action "assertEq(int256,int256)"   $ assertEq (AbiIntType 256)
  , action "assertEq(address,address)" $ assertEq AbiAddressType
  , action "assertEq(bytes32,bytes32)" $ assertEq (AbiBytesType 32)
  , action "assertEq(string,string)"   $ assertEq (AbiStringType)
  , action "assertEq(bytes,bytes)"     $ assertEq AbiBytesDynamicType
  --
  , action "assertNotEq(bool,bool)"       $ assertNotEq AbiBoolType
  , action "assertNotEq(uint256,uint256)" $ assertNotEq (AbiUIntType 256)
  , action "assertNotEq(int256,int256)"   $ assertNotEq (AbiIntType 256)
  , action "assertNotEq(address,address)" $ assertNotEq AbiAddressType
  , action "assertNotEq(bytes32,bytes32)" $ assertNotEq (AbiBytesType 32)
  , action "assertNotEq(string,string)"   $ assertNotEq (AbiStringType)
  , action "assertNotEq(bytes,bytes)"      $ assertNotEq AbiBytesDynamicType
  --
  , action "assertLt(uint256,uint256)" $ assertLt (AbiUIntType 256)
  , action "assertLt(int256,int256)"   $ assertSLt (AbiIntType 256)
  , action "assertLe(uint256,uint256)" $ assertLe (AbiUIntType 256)
  , action "assertLe(int256,int256)"   $ assertSLe (AbiIntType 256)
  , action "assertGt(uint256,uint256)" $ assertGt (AbiUIntType 256)
  , action "assertGt(int256,int256)"   $ assertSGt (AbiIntType 256)
  , action "assertGe(uint256,uint256)" $ assertGe (AbiUIntType 256)
  , action "assertGe(int256,int256)"   $ assertSGe (AbiIntType 256)
  --
  , action "assertApproxEqAbs(uint256,uint256,uint256)" $ assertApproxEqAbsUint
  , action "assertApproxEqAbs(int256,int256,uint256)"   $ assertApproxEqAbsInt
  --
  , action "assertApproxEqRel(uint256,uint256,uint256)" $ assertApproxEqRelUint
  , action "assertApproxEqRel(int256,int256,uint256)"   $ assertApproxEqRelInt
  --
  -- Variants with a trailing `err` string. The string is decoded away and never
  -- used; each behaves exactly like its non-message counterpart.
  , action "assertTrue(bool,string)" $ withMsg 1 assertTrue
  , action "assertFalse(bool,string)" $ withMsg 1 assertFalse
  --
  , action "assertEq(bool,bool,string)"       $ withMsg 2 (assertEq AbiBoolType)
  , action "assertEq(uint256,uint256,string)" $ withMsg 2 (assertEq (AbiUIntType 256))
  , action "assertEq(int256,int256,string)"   $ withMsg 2 (assertEq (AbiIntType 256))
  , action "assertEq(address,address,string)" $ withMsg 2 (assertEq AbiAddressType)
  , action "assertEq(bytes32,bytes32,string)" $ withMsg 2 (assertEq (AbiBytesType 32))
  , action "assertEq(string,string,string)"   $ assertEqMsgDyn AbiStringType
  , action "assertEq(bytes,bytes,string)"      $ assertEqMsgDyn AbiBytesDynamicType
  --
  , action "assertNotEq(bool,bool,string)"       $ withMsg 2 (assertNotEq AbiBoolType)
  , action "assertNotEq(uint256,uint256,string)" $ withMsg 2 (assertNotEq (AbiUIntType 256))
  , action "assertNotEq(int256,int256,string)"   $ withMsg 2 (assertNotEq (AbiIntType 256))
  , action "assertNotEq(address,address,string)" $ withMsg 2 (assertNotEq AbiAddressType)
  , action "assertNotEq(bytes32,bytes32,string)" $ withMsg 2 (assertNotEq (AbiBytesType 32))
  , action "assertNotEq(string,string,string)"   $ assertNotEqMsgDyn AbiStringType
  , action "assertNotEq(bytes,bytes,string)"      $ assertNotEqMsgDyn AbiBytesDynamicType
  --
  , action "assertLt(uint256,uint256,string)" $ withMsg 2 (assertLt (AbiUIntType 256))
  , action "assertLt(int256,int256,string)"   $ withMsg 2 (assertSLt (AbiIntType 256))
  , action "assertLe(uint256,uint256,string)" $ withMsg 2 (assertLe (AbiUIntType 256))
  , action "assertLe(int256,int256,string)"   $ withMsg 2 (assertSLe (AbiIntType 256))
  , action "assertGt(uint256,uint256,string)" $ withMsg 2 (assertGt (AbiUIntType 256))
  , action "assertGt(int256,int256,string)"   $ withMsg 2 (assertSGt (AbiIntType 256))
  , action "assertGe(uint256,uint256,string)" $ withMsg 2 (assertGe (AbiUIntType 256))
  , action "assertGe(int256,int256,string)"   $ withMsg 2 (assertSGe (AbiIntType 256))
  --
  , action "assertApproxEqAbs(uint256,uint256,uint256,string)" $ withMsg 3 assertApproxEqAbsUint
  , action "assertApproxEqAbs(int256,int256,uint256,string)"   $ withMsg 3 assertApproxEqAbsInt
  --
  , action "assertApproxEqRel(uint256,uint256,uint256,string)" $ withMsg 3 assertApproxEqRelUint
  , action "assertApproxEqRel(int256,int256,uint256,string)"   $ withMsg 3 assertApproxEqRelInt
  --
  , action "toString(address)" $ toStringCheat AbiAddressType
  , action "toString(bool)"    $ toStringCheat AbiBoolType
  , action "toString(uint256)" $ toStringCheat (AbiUIntType 256)
  , action "toString(int256)"  $ toStringCheat (AbiIntType 256)
  , action "toString(bytes32)" $ toStringCheat (AbiBytesType 32)
  , action "toString(bytes)"   $ toStringCheat AbiBytesDynamicType
  ]
  where
    action s f = (abiKeccak s, f (abiKeccak s))
    either' v l r = either l r v
    frameReturn :: VMOps t => AbiValue -> EVM t ()
    frameReturn v = frameReturnBuf $ encodeAbiValue v
    frameReturnBuf :: VMOps t => ByteString -> EVM t ()
    frameReturnBuf buf = frameReturnExpr $ ConcreteBuf buf
    frameReturnExpr :: VMOps t => Expr Buf -> EVM t ()
    frameReturnExpr e = finishFrame (FrameReturned e)
    frameRevert :: VMOps t => ByteString -> EVM t ()
    frameRevert err = finishFrame (FrameReverted $ errorMsg err)
    continueOnce cont = do
      assign #result Nothing
      cont
    doStop = finishFrame (FrameReturned mempty)
    randomWord lower upper = do
      n <- use (#cheats % #randomCalls)
      assign (#cheats % #randomCalls) (n + 1)
      let var = Var ("randomUint-" <> pack (show n))
      resultWord <- whenSymbolicElse
        (do
          pushTo #constraints (PLEq lower var)
          pushTo #constraints (PLEq var upper)
          pure var)
        (do
          value <- use (#config % #randomValues % at var)
          pure $ case (value, lower, upper) of
            (Just v, Lit l, Lit h) | l <= v && v <= h -> Lit v
            _ -> lower)
      frameReturnExpr (writeWord (Lit 0) resultWord mempty)

    arbitraryStorageH sig input = case decodeStaticArgs 0 1 input of
      [a] | Just target@(LitAddr addr) <- wordToAddr a -> fetchAccount target $ \c -> do
        used <- use (#cheats % #arbitraryAccounts)
        case c.code of
          RuntimeCode (ConcreteRuntimeCode code) | BS.null code -> frameRevert "arbitrary storage requires deployed code"
          _ | addr `member` used || isJust (Expr.getAddr c.storage) -> frameRevert "storage is already arbitrary"
            | otherwise -> do
                let install store = modifying (#env % #contracts % ix target) $ \account ->
                      account & set #storage store & set #origStorage store
                              & set #external False & set #chainStorage False
                whenSymbolicElse (install (AbstractStore target Nothing)) $ do
                  slots <- use (#config % #arbitraryStorage % at addr)
                  maybe (pure ()) (install . ConcreteStore) slots
                modifying (#cheats % #arbitraryAccounts) (insert addr)
                doStop
      _ -> vmError (BadCheatCode "arbitrary storage requires a concrete address" sig)

    assertTrue sig input =
      case decodeBuf [AbiBoolType] input of
        (CAbi [AbiBool True],"") -> doStop
        (CAbi [AbiBool False],"") -> frameRevert "assertion failed"
        (SAbi [eword],"") -> case (Expr.simplify (Expr.iszero eword)) of
          Lit 1 -> frameRevert "assertion failed"
          Lit 0 -> doStop
          ew -> branch (?conf).maxDepth ew $ \case
            True -> frameRevert "assertion failed"
            False -> doStop
        k -> vmError $ BadCheatCode ("assertTrue(bool) parameter decoding failed: " <> show k) sig
    assertFalse sig input =
      case decodeBuf [AbiBoolType] input of
        (CAbi [AbiBool False],"") -> doStop
        (CAbi [AbiBool True],"") -> frameRevert "assertion failed"
        (SAbi [eword],"") -> case (Expr.simplify (Expr.iszero eword)) of
          Lit 0 -> frameRevert "assertion failed"
          Lit 1 -> doStop
          ew -> branch (?conf).maxDepth ew $ \case
            False -> frameRevert "assertion failed"
            True -> doStop
        k -> vmError $ BadCheatCode ("assertFalse(bool) parameter decoding failed: " <> show k) sig
    -- ABI strings are raw bytes with no enforced encoding, so decode
    -- leniently: invalid UTF-8 must not crash cheatcode handling (#1076)
    toString = unpack . decodeUtf8With lenientDecode
    strip0x s = if "0x" `isPrefixOf` s then drop 2 s else s
    stringToBool :: String -> Either ByteString Bool
    stringToBool s = case s of
      "true" -> Right True
      "True" -> Right True
      "false" -> Right False
      "False" -> Right False
      _ -> Left "invalid value"
    stringToWord256 :: String -> Either ByteString Word256
    stringToWord256 s = maybeToEither "invalid W256 value" $ readMaybe s
    stringToInt256 :: String -> Either ByteString Int256
    stringToInt256 s = maybeToEither "invalid Int256 value" $ readMaybe s
    stringToAddress :: String -> Either ByteString Addr
    stringToAddress s = fmap Addr $ maybeToEither "invalid address value" $ readMaybe s
    stringToBytes32 :: String -> Either ByteString ByteString
    stringToBytes32 s = fmap word256Bytes $ maybeToEither "invalid bytes32 value" $ readMaybe s
    stringToByteString :: String -> Either ByteString ByteString
    stringToByteString = Right . Char8.pack
    stringHexToByteString :: String -> Either ByteString ByteString
    stringHexToByteString s = either (const $ Left "invalid bytes value") Right $ BS16.decodeBase16Untyped . Char8.pack . strip0x $ s
    paramDecodeErr abitype name abivals = name <> "(" <> (show abitype) <> "," <> (show abitype) <>
      ")  parameter decoding failed. Error: " <> show abivals
    revertErr a b comp = frameRevert $ "assertion failed: " <>
      BS8.pack (show a) <> " " <> comp <> " " <> BS8.pack (show b)
    -- 1e18 (100% in foundry's 18-decimal fixed point) as Integer and W256
    scale1e18 :: Integer
    scale1e18 = 10^(18::Int)
    scale1e18W :: W256
    scale1e18W = 10^(18::Int)
    -- largest absDelta with absDelta*1e18 < 2^256 (symbolic overflow guard)
    maxSafeRelDelta :: W256
    maxSafeRelDelta = (maxBound :: W256) `Prelude.div` scale1e18W
    -- shared rel-assertion failure message; realDelta is pre-rendered
    relFailMsg :: Show a => a -> a -> Word256 -> String -> ByteString
    relFailMsg a b maxPercentDelta realDelta = "assertion failed: " <>
      BS8.pack (show a) <> " !~= " <> BS8.pack (show b) <>
      " (max delta: " <> BS8.pack (show maxPercentDelta) <>
      ", real delta: " <> BS8.pack realDelta <> ")"
    genAssert = genAssertN []
    -- like genAssert but ignores `extra` trailing ABI args (the err-string
    -- overloads). Only used directly for string operands; static operands strip
    -- the err arg upstream via withMsg to keep the symbolic path.
    genAssertN extra comp exprComp invComp name abitype sig input = do
      case decodeBuf ([abitype, abitype] ++ extra) input of
        (CAbi (a:b:_),"") | a `comp` b -> doStop
        (CAbi (a:b:_),"")-> revertErr a b invComp
        (SAbi (ew1:ew2:_),"") -> case (Expr.simplify (Expr.iszero $ exprComp ew1 ew2)) of
          Lit 0 -> doStop
          Lit _ -> revertErr ew1 ew2 invComp
          ew -> branch (?conf).maxDepth ew $ \case
            False -> doStop
            True -> revertErr ew1 ew2 invComp
        abivals -> vmError (BadCheatCode (paramDecodeErr abitype name abivals) sig)
    -- keep the first n 32-byte head words, dropping the trailing err string so
    -- operand-only handlers decode normally (and keep SAbi for symbolic operands)
    keepHeadWords n input =
      foldr (\i acc -> let off = Lit (fromIntegral (i * 32 :: Int))
                       in writeWord off (readWord off input) acc)
            mempty [0 .. n - 1]
    -- Run a no-message handler after stripping the trailing `err` string.
    withMsg n handler sig input = handler sig (keepHeadWords n input)
    -- dynamic operands (string/bytes) can't be sliced: decode [op,op,string] and
    -- compare the first two concretely (no symbolic path), ignoring the err string
    assertEqMsgDyn    op = genAssertN [AbiStringType] (==) Expr.eq "!=" "assertEq" op
    assertNotEqMsgDyn op = genAssertN [AbiStringType] (/=) (\a b -> Expr.iszero $ Expr.eq a b) "==" "assertNotEq" op
    assertEq =    genAssert (==) Expr.eq "!=" "assertEq"
    assertNotEq = genAssert (/=) (\a b -> Expr.iszero $ Expr.eq a b) "==" "assertNotEq"
    assertLt =    genAssert (<)  Expr.lt ">=" "assertLt"
    assertSLt =   genAssert (<)  Expr.slt ">=" "assertLt"
    assertGt =    genAssert (>)  Expr.gt "<=" "assertGt"
    assertSGt =   genAssert (>)  Expr.sgt "<=" "assertGt"
    assertLe =    genAssert (<=) Expr.leq ">" "assertLe"
    assertSLe =   genAssert (<=) (\a b -> Expr.iszero $ Expr.sgt a b) ">" "assertLe"
    assertGe =    genAssert (>=) Expr.geq "<" "assertGe"
    assertSGe =   genAssert (>=) (\a b -> Expr.iszero $ Expr.slt a b) "<" "assertGe"
    -- | assertApproxEqAbs for uint256: passes when |left - right| <= maxDelta
    assertApproxEqAbsUint sig input = do
      case decodeBuf [AbiUIntType 256, AbiUIntType 256, AbiUIntType 256] input of
        (CAbi [AbiUInt _ a, AbiUInt _ b, AbiUInt _ maxDelta],"") ->
          let delta = if a > b then a - b else b - a
          in if delta <= maxDelta then doStop
             else frameRevert $ "assertion failed: " <>
               BS8.pack (show a) <> " !~= " <> BS8.pack (show b) <>
               " (max delta: " <> BS8.pack (show maxDelta) <>
               ", real delta: " <> BS8.pack (show delta) <> ")"
        (SAbi [ew1, ew2, ew3],"") ->
          -- delta = max(a,b) - min(a,b); check delta <= maxDelta
          let delta = Expr.sub (Expr.max ew1 ew2) (Expr.min ew1 ew2)
          in case Expr.simplify (Expr.iszero $ Expr.leq delta ew3) of
            Lit 0 -> doStop
            Lit _ -> frameRevert $ "assertion failed: assertApproxEqAbs (symbolic)"
            ew -> branch (?conf).maxDepth ew $ \case
              False -> doStop
              True -> frameRevert "assertion failed: assertApproxEqAbs (symbolic)"
        abivals -> vmError (BadCheatCode ("assertApproxEqAbs(uint256,uint256,uint256) parameter decoding failed: " <> show abivals) sig)
    -- | assertApproxEqAbs for int256: passes when delta(left, right) <= maxDelta
    -- delta for same sign: |a - b|; for opposite signs: |a| + |b|
    -- If |a| + |b| overflows uint256, report assertion failure (safer than wrapping)
    assertApproxEqAbsInt sig input = do
      case decodeBuf [AbiIntType 256, AbiIntType 256, AbiUIntType 256] input of
        (CAbi [AbiInt _ a, AbiInt _ b, AbiUInt _ maxDelta],"") ->
          let -- fromIntegral IsInt256->Word256 reinterprets bits; for minBound this gives 2^255 which is correct
              absI x = if x == minBound then fromIntegral (maxBound :: Int256) + 1
                        else fromIntegral (abs x) :: Word256
              absA = absI a
              absB = absI b
              sameSign = (a >= 0 && b >= 0) || (a < 0 && b < 0)
              -- Same sign: |a - b| = ||a| - |b||
              -- Opposite signs: |a - b| = |a| + |b| (no overflow: max is 2^256 - 1)
              delta = if sameSign
                      then if absA > absB then absA - absB else absB - absA
                      else absA + absB
          in if delta <= maxDelta then doStop
             else frameRevert $ "assertion failed: " <>
               BS8.pack (show a) <> " !~= " <> BS8.pack (show b) <>
               " (max delta: " <> BS8.pack (show maxDelta) <>
               ", real delta: " <> BS8.pack (show delta) <> ")"
        (SAbi [ew1, ew2, ew3],"") ->
          -- |a - b| always fits in a uint256, so the larger minus the smaller
          -- (signed order) modulo 2^256 is exact
          let delta = ITE (Expr.slt ew1 ew2) (Expr.sub ew2 ew1) (Expr.sub ew1 ew2)
          in case Expr.simplify (Expr.iszero $ Expr.leq delta ew3) of
            Lit 0 -> doStop
            Lit _ -> frameRevert "assertion failed: assertApproxEqAbs (symbolic)"
            ew -> branch (?conf).maxDepth ew $ \case
              False -> doStop
              True -> frameRevert "assertion failed: assertApproxEqAbs (symbolic)"
        abivals -> vmError (BadCheatCode ("assertApproxEqAbs(int256,int256,uint256) parameter decoding failed: " <> show abivals) sig)
    -- | assertApproxEqRel(uint256): pass iff |a-b|*1e18/b <= maxPercentDelta
    -- (1e18 == 100%, denominator is the reference b), per forge-std. Special cases:
    -- b==0&&a==0 -> pass; b==0&&a/=0 -> "undefined"; result > uint256 -> overflow.
    assertApproxEqRelUint sig input = do
      case decodeBuf [AbiUIntType 256, AbiUIntType 256, AbiUIntType 256] input of
        (CAbi [AbiUInt _ a, AbiUInt _ b, AbiUInt _ maxPercentDelta],"")
          | b == 0 ->
            if a == 0 then doStop
            else frameRevert $ relFailMsg a b maxPercentDelta "undefined"
          | otherwise ->
            let absDelta = if a > b then a - b else b - a
                -- in Integer to avoid the intermediate overflow (foundry uses U512)
                percentDelta = (toInteger absDelta * scale1e18) `Prelude.div` toInteger b
            in if percentDelta > toInteger (maxBound :: Word256)
               then frameRevert "assertion failed: overflow in delta calculation"
               else if percentDelta <= toInteger maxPercentDelta then doStop
               else frameRevert $ relFailMsg a b maxPercentDelta (show percentDelta)
        (SAbi [ew1, ew2, ew3],"") ->
          -- Sound encoding: Expr.mul truncates mod 2^256, so it's only trustworthy
          -- when absDelta*1e18 can't overflow (absDelta <= maxSafeRelDelta). Pass
          -- only when provably within bound; overflow-possible or b==0&&a/=0 fail
          -- (b==0&&a==0 passes). May give false positives, never an unsound pass.
          let absDelta     = Expr.sub (Expr.max ew1 ew2) (Expr.min ew1 ew2)
              percentDelta = Expr.div (Expr.mul absDelta (Lit scale1e18W)) ew2
              bZero        = Expr.iszero ew2
              aNotZero     = Expr.iszero (Expr.iszero ew1)
              overflow     = Expr.gt absDelta (Lit maxSafeRelDelta)
              pdExceeds    = Expr.gt percentDelta ew3
              -- fail iff (b == 0 && a /= 0) || (b /= 0 && (overflow || pd > max))
              failCond     = Expr.or (Expr.and bZero aNotZero)
                                     (Expr.and (Expr.iszero bZero) (Expr.or overflow pdExceeds))
          in case Expr.simplify failCond of
            Lit 0 -> doStop
            Lit _ -> frameRevert "assertion failed: assertApproxEqRel (symbolic)"
            ew -> branch (?conf).maxDepth ew $ \case
              False -> doStop
              True -> frameRevert "assertion failed: assertApproxEqRel (symbolic)"
        abivals -> vmError (BadCheatCode ("assertApproxEqRel(uint256,uint256,uint256) parameter decoding failed: " <> show abivals) sig)
    -- | assertApproxEqRel(int256): as uint, but signed absDelta (same sign
    -- ||a|-|b||, opposite |a|+|b|) over denominator |b|.
    assertApproxEqRelInt sig input = do
      case decodeBuf [AbiIntType 256, AbiIntType 256, AbiUIntType 256] input of
        (CAbi [AbiInt _ a, AbiInt _ b, AbiUInt _ maxPercentDelta],"") ->
          let -- fromIntegral Int256->Word256 reinterprets bits; for minBound this gives 2^255 which is correct
              absI x = if x == minBound then fromIntegral (maxBound :: Int256) + 1
                        else fromIntegral (abs x) :: Word256
              absA = absI a
              absB = absI b
              sameSign = (a >= 0 && b >= 0) || (a < 0 && b < 0)
              absDelta = if sameSign
                         then if absA > absB then absA - absB else absB - absA
                         else absA + absB
          in if b == 0
             then if a == 0 then doStop
                  else frameRevert $ relFailMsg a b maxPercentDelta "undefined"
             else
               let percentDelta = (toInteger absDelta * scale1e18) `Prelude.div` toInteger absB
               in if percentDelta > toInteger (maxBound :: Word256)
                  then frameRevert "assertion failed: overflow in delta calculation"
                  else if percentDelta <= toInteger maxPercentDelta then doStop
                  else frameRevert $ relFailMsg a b maxPercentDelta (show percentDelta)
        (SAbi [_, _, _],"") ->
          -- A sound signed encoding isn't expressible with hevm's Expr (would need
          -- full-precision signed abs + |b| division), so we conservatively fail
          -- rather than risk an unsound pass. May be a false positive.
          frameRevert "assertion failed: assertApproxEqRel (symbolic int256 operands not supported)"
        abivals -> vmError (BadCheatCode ("assertApproxEqRel(int256,int256,uint256) parameter decoding failed: " <> show abivals) sig)
    toStringCheat abitype sig input = do
      case decodeBuf [abitype] input of
        (CAbi [val],"") -> frameReturn $ AbiTuple $ V.fromList [AbiString $ Char8.pack $ show val]
        _ -> vmError (BadCheatCode ("toString parameter decoding failed for " <> show abitype) sig)

-- * expectRevert support
--
-- The cheat captures the depth of the call stack so that when the immediately
-- following sub-call returns/reverts at the same depth, finishFrame consumes
-- the expectation and rewrites the result.

setExpectedRevert
  :: VMOps t => Maybe (Expr Buf) -> Bool -> Maybe (Expr EAddr) -> EVM t ()
setExpectedRevert reasonExp isPartial reverterExp = do
  vm <- get
  case vm.cheats.expectedRevert of
    Just _ ->
      finishFrame (FrameReverted (assertionFailedBuf "expectRevert: previous expectation not yet consumed"))
    Nothing -> do
      assign (#cheats % #expectedRevert) $ Just ExpectedRevert
        { reason         = reasonExp
        , partialMatch   = isPartial
        , reverter       = reverterExp
        , depth          = length vm.frames
        , actualReverter = Nothing
        }
      finishFrame (FrameReturned mempty)

-- | ABI-encode an Error(string) revert payload.
errorMsg :: ByteString -> Expr Buf
errorMsg err = ConcreteBuf $ selector "Error(string)" <> encodeAbiValue (AbiTuple $ V.fromList [AbiString err])

assertionFailedBuf :: ByteString -> Expr Buf
assertionFailedBuf msg = errorMsg ("assertion failed: " <> msg)

-- | If a concrete buffer is an Error(string)-encoded revert, return the inner
-- string bytes. Otherwise Nothing.
stripErrorPrefix :: ByteString -> Maybe ByteString
stripErrorPrefix bs
  | BS.length bs < 4 = Nothing
  | BS.take 4 bs /= selector "Error(string)" = Nothing
  | otherwise = case decodeBuf [AbiStringType] (ConcreteBuf (BS.drop 4 bs)) of
      (CAbi [AbiString inner], _) -> Just inner
      _ -> Nothing

-- | Outcome of matching an expectation against an actual revert.
-- 'Indeterminate' carries the reason a concrete decision could not be made;
-- the caller should bail with an unexpected-symbolic error. A definite
-- 'Mismatch' takes precedence over an 'Indeterminate' on a different axis, so
-- an indeterminate reason check cannot mask a known reverter mismatch (and
-- vice versa).
data RevertMatch
  = Match
  | Mismatch
  | Indeterminate String
  deriving (Eq, Show)

matchExpectedRevert
  :: ExpectedRevert -> Expr Buf -> Expr EAddr -> RevertMatch
matchExpectedRevert e actual reverterAddr = combine reasonMatches reverterMatches
  where
    combine Mismatch     _            = Mismatch
    combine _            Mismatch     = Mismatch
    combine (Indeterminate s) _            = Indeterminate s
    combine _            (Indeterminate s) = Indeterminate s
    combine Match        Match        = Match

    reasonMatches = case e.reason of
      Nothing -> Match
      Just expected
        | e.partialMatch -> matchPartialPrefix expected actual
        | otherwise      -> matchFullReason   expected actual

    reverterMatches = case e.reverter of
      Nothing -> Match
      Just want -> case (want, reverterAddr) of
        (LitAddr a, LitAddr b) -> if a == b then Match else Mismatch
        (SymAddr a, SymAddr b) -> if a == b then Match else Mismatch
        (SymAddr a, LitAddr b) -> Indeterminate $ "cannot compare concrete and symbolic addresses: " ++ (unpack a) ++ " and " ++ (show b)
        (LitAddr a, SymAddr b) -> Indeterminate $ "cannot compare concrete and symbolic addresses: " ++ (show a) ++ " and " ++ (unpack b)
        _ -> internalError "unexpected GVar"

-- | Compare only the first four bytes (selector). Succeeds when both sides have
-- a concrete 4-byte prefix even if the rest of the buffer is symbolic.
matchPartialPrefix :: Expr Buf -> Expr Buf -> RevertMatch
matchPartialPrefix expected actual = case (prefix4 (Expr.simplify expected), prefix4 (Expr.simplify actual)) of
  (Right e, Right a)   -> if e == a then Match else Mismatch
  (Left s, _)          -> Indeterminate s
  (_, Left s)          -> Indeterminate s
  where
    prefix4 :: Expr Buf -> Either String ByteString
    prefix4 buf = BS.pack <$> traverse (toLitByte . Expr.simplify . flip Expr.readByte buf . Lit) [0..3]
    toLitByte :: Expr Byte -> Either String Word8
    toLitByte (LitByte w) = Right w
    toLitByte _           = Left "first 4 bytes of revert data are symbolic"

-- | Full-buffer reason match. Both sides are normalized by stripping an
-- Error(string) wrapper if present, so a wrapped expected matches a raw actual
-- inner string and vice versa.
matchFullReason :: Expr Buf -> Expr Buf -> RevertMatch
matchFullReason expected actual = case (Expr.simplify expected, Expr.simplify actual) of
  (ConcreteBuf eBs, ConcreteBuf aBs) ->
    let normalize bs = fromMaybe bs (stripErrorPrefix bs)
    in if normalize eBs == normalize aBs then Match else Mismatch
  _ -> Indeterminate "revert data is symbolic"

-- Compare a short prefix and then whole words, keeping ABI arguments aligned.
equalRevertData :: Expr Buf -> Expr Buf -> Maybe (Expr EWord)
equalRevertData a b = do
  n <- maybeLitWordSimp (bufLength a)
  m <- maybeLitWordSimp (bufLength b)
  let r = n `mod` 32
      prefix = [Expr.eq (readBytes (unsafeInto r) (Lit 0) a) (readBytes (unsafeInto r) (Lit 0) b) | r /= 0]
      args = [Expr.eq (readWord (Lit k) a) (readWord (Lit k) b) | k <- takeWhile (< n) [r,r+32..]]
  if n /= m then Just (Lit 0)
  else if n > 4096 then Nothing
  else Just (Expr.simplify (foldl' Expr.and (Lit 1) (prefix <> args)))

-- | Dummy success returndata used when swallowing a matched revert at a CALL
-- boundary. 8192 zero bytes — large enough to satisfy Solidity's return-data
-- decoders for any reasonable return type. Matches foundry's
-- @DUMMY_CALL_OUTPUT@ in @crates/cheatcodes/src/test/revert_handlers.rs@:
-- https://github.com/foundry-rs/foundry/blob/master/crates/cheatcodes/src/test/revert_handlers.rs
dummySuccessReturn :: Expr Buf
dummySuccessReturn = ConcreteBuf (BS.replicate 8192 0)

-- | Sentinel address pushed on the stack when swallowing a matched CREATE
-- revert. Matches foundry's @DUMMY_CREATE_ADDRESS@ (= 0x01) in
-- @crates/cheatcodes/src/test/revert_handlers.rs@ so tests that inspect the
-- LHS of @new C()@ after expectRevert behave identically across both tools:
-- https://github.com/foundry-rs/foundry/blob/master/crates/cheatcodes/src/test/revert_handlers.rs
dummyCreateAddress :: Expr EAddr
dummyCreateAddress = LitAddr 1

-- * General call implementation ("delegateCall")
-- note that the continuation is ignored in the precompile case
delegateCall
  :: forall t . (VMOps t, ?op :: Word8, ?conf :: Config, Typeable t)
  => Contract
  -> Gas t
  -> Expr EAddr
  -> Expr EAddr
  -> Expr EWord
  -> Expr EWord
  -> Expr EWord
  -> Expr EWord
  -> Expr EWord
  -> [Operand t]
  -> (Expr EAddr -> EVM t ()) -- fallback
  -> (Expr EAddr -> EVM t ()) -- continue
  -> EVM t ()
delegateCall this gasGiven xTo xContext xValue xInOffset xInSize xOutOffset xOutSize xs fallback continue
  = do
    cheats <- use (#config % #allowCheatCodes)
    if cheats && xTo == cheatCode
    then cheat gasGiven (xInOffset, xInSize) (xOutOffset, xOutSize) xs
    else if cheats && xTo == consoleAddr
    then do
      calldata <- readMemory xInOffset xInSize
      pushTrace $ ConsoleLog calldata
      assign' (#state % #stack) (literalWord 1 : xs)
      assign (#state % #returndata) mempty
      next
    else accessMemoryRange xInOffset xInSize $
      accessMemoryRange xOutOffset xOutSize $ do
        -- Pay for memory and value before the first read. A failing
        -- second access retains the authority, not its implementation.
        fee <- gets (.block.schedule.g_callvalue)
        whenSymbolicElse lookupTarget $
          accessAndBurn xTo (if forceLit xValue == 0 then 0 else fee) lookupTarget
  where
    lookupTarget
      | isPrecompileAddr xTo =
          forceConcreteAddr2 (xTo, xContext) "Cannot call precompile with symbolic addresses" $
            \(a, b) -> precompiledContract this gasGiven a b xValue xInOffset xInSize xOutOffset xOutSize xs
      | otherwise = fetchAccountWithFallback xTo betterFallback (dispatch xTo)
    checks k =
      callChecks this gasGiven xContext xValue xs $ \accountCharge xGas -> do
        resetCaller <- use $ #state % #prank % #resetCaller
        when resetCaller $ assign (#state % #prank % #overrideCaller) Nothing
        k accountCharge xGas
    betterFallback addr = onlyDeployed (forceEAddrToEWord addr)
      (\_ -> checks (\_ _ -> fallback addr)) $ \a -> fetchAccount a (dispatch a)
    dispatch addr target = case target.code of
      UnknownCode _ -> betterFallback addr
      _ -> case delegationTarget target of
        Nothing -> checks (actualCall target addr addr)
        Just delegateAddr -> accessAndBurn (LitAddr delegateAddr) 0 $
          checks $ \accountCharge xGas ->
            -- EIP-7702: follow exactly one pointer. Keep the authority as
            -- the call target, but use the implementation for code and jumps.
            fetchAccount (LitAddr delegateAddr) $ \implementation ->
              if isPrecompileAddr' delegateAddr
                then actualCall emptyContract addr (LitAddr delegateAddr) accountCharge xGas
                else case implementation.code of
                  UnknownCode _ -> fallback (LitAddr delegateAddr)
                  _ -> actualCall implementation addr (LitAddr delegateAddr) accountCharge xGas
    actualCall target addr codeAddr accountCharge xGas = do
        vm0 <- get
        forwardGas xGas $ do
          calldata <- readMemory xInOffset xInSize
          abi <- maybeLitWordSimp . readBytes 4 (Lit 0) <$> readMemory xInOffset (Lit 4)
          let newContext = CallContext
                            { target    = addr
                            , context   = xContext
                            , offset    = xOutOffset
                            , size      = xOutSize
                            , codehash  = target.codehash
                            , callreversion = vm0.env.contracts
                            , subState  = vm0.tx.subState
                            , abi
                            , calldata
                            }
          pushTrace (FrameTrace newContext)
          next
          vm1 <- get
          pushTo #frames $ Frame
            { state = vm1.state { stack = xs }
            , accountCharge
            , context = newContext
            , logs = vm1.logs
            , iterations = vm1.exploration.iterations
            }
          assign (#exploration % #iterations) mempty

          let clearInitCode = \case
                (InitCode _ _) -> InitCode mempty mempty
                a -> a

          newMemory <- ConcreteMemory <$> VS.Mutable.new 0
          zoom #state $ do
            assign #gas xGas
            assign #reservoir (StateGas.child vm1.state.reservoir)
            assign #lastGasReading Nothing
            assign #mayRefill False
            assign #pc 0
            assign #code (clearInitCode target.code)
            assign #stack mempty
            assign #memory newMemory
            assign #memorySize 0
            assign #symMemorySize Nothing
            assign #returndata mempty
            modifying' #callEnv $ \ctx -> ctx { codeContract = codeAddr, calldata }
            assign #prank noPrank
          continue addr

-- -- * Contract creation

-- Amsterdam's account_deployable checks nonce and code. A successful
-- creation discards any previous storage at the destination.
collision :: Maybe Contract -> Bool
collision = maybe False (\c -> c.nonce /= Just 0 || not (codeEmpty c))

-- Both opcodes pay for initcode words. CREATE2 also hashes the input.
createCost :: FeeSchedule Word64 -> Expr EWord -> Bool -> Word64
createCost FeeSchedule{..} size hashNeeded =
  g_create + (g_initcodeword + if hashNeeded then g_sha3word else 0)
    * ceilDiv (unsafeInto (forceLit size)) 32

-- Check the limit before copying, hashing or fetching the new address.
-- An oversized input faults the *parent*, unlike a code deposit failure.
-- Split symbolic lengths at the limit before enumerating feasible sizes.
withInitCodeSize :: (?conf :: Config, VMOps t)
  => W256 -> Expr EWord -> (Expr EWord -> EVM t ()) -> EVM t ()
withInitCodeSize runtime size k =
  let limit = initCodeLimit runtime
      fault = vmError (MaxInitCodeSizeExceeded limit size)
  in case maybeLitWordSimp size of
    Just n -> if n > limit then fault else k (Lit n)
    Nothing -> branch (?conf).maxDepth (Expr.gt size (Lit limit)) $ \case
      True -> fault
      False -> forceConcrete size "symbolic initcode size" (k . Lit)

create :: forall t. (?op :: Word8, ?conf::Config, VMOps t)
  => Expr EAddr -> Expr EWord -> [Operand t] -> Expr EAddr -> Expr Buf -> EVM t ()
create self xValue xs newAddr initCode = do
  vm <- get
  assign (#state % #returndata) mempty
  let creator = fromMaybe (internalError "missing CREATE caller") (Map.lookup self vm.env.contracts)
      abort err = do
        assign' (#state % #stack) (literalWord 0 : xs)
        pushTrace $ ErrorTrace err
        next
  -- Preflight failures never access or warm the destination, buy an
  -- account or advance the creator nonce.
  if creator.nonce == Just maxBound then abort NonceOverflow
  else if length vm.frames >= 1024 then abort CallDepthLimitReached
  else branch (?conf).maxDepth (Expr.gt xValue creator.balance) $ \case
    True -> abort (BalanceTooLow xValue creator.balance)
    False -> case (Map.lookup newAddr vm.env.contracts, newAddr) of
      (Nothing, LitAddr a) -> query $ PleaseFetchContract a EmptyBase $ \c -> do
        unless (accountEmpty c && not c.chainStorage) $
          assign (#env % #contracts % at newAddr) (Just c)
        assign #result Nothing
        dispatch
      _ -> dispatch
  where
    dispatch = do
      vm0 <- get
      _ <- accessAccountForGas newAddr
      let accountCharge = if accountExists newAddr vm0 then 0 else StateGas.newAccountCost
      readAccount newAddr $ chargeStateGas accountCharge $ do
        available <- use (#state % #gas)
        let xGas = toGas (maybe 0 allButOne64th (gasWord available))
        spawn vm0 accountCharge xGas

    spawn :: VM t -> Word64 -> Gas t -> EVM t ()
    spawn vm0 accountCharge xGas =
      -- A collision consumes the init code allowance without entering a frame.
      if collision (Map.lookup newAddr vm0.env.contracts) then burn' xGas $ do
        assign' (#state % #stack) (literalWord 0 : xs)
        modifying (#env % #contracts % ix self % #nonce) (fmap ((+) 1))
        next
      else case parseInitCode initCode of
          Nothing -> unexpectedSymArg "initcode must have a concrete prefix" ([] :: [Expr EWord])
          Just c -> forwardGas xGas $ do
            -- The destination stays warm if the init code reverts.
            subStateBeforeInit <- use (#tx % #subState)
            let
              newContract = initialContract c
              newContext  =
                CreationContext { address   = newAddr
                                , codehash  = newContract.codehash
                                , createreversion = vm0.env.contracts
                                , subState  = subStateBeforeInit
                                }

            zoom (#env % #contracts) $ do
              oldAcc <- use (at newAddr)
              let oldBal = maybe (Lit 0) (.balance) oldAcc

              assign (at newAddr) (Just (newContract & #balance .~ oldBal))
              modifying (ix self % #nonce) (fmap ((+) 1))

            let
              resetStorage :: Expr Storage -> Expr Storage
              resetStorage = \case
                  ConcreteStore _ -> ConcreteStore mempty
                  AbstractStore a Nothing -> AbstractStore a Nothing
                  SStore _ _ p -> resetStorage p
                  AbstractStore _ (Just _) -> internalError "unexpected logical store in EVM.hs"
                  GVar _  -> internalError "unexpected global variable"

            modifying (#env % #contracts % ix newAddr % #storage) resetStorage
            modifying (#env % #contracts % ix newAddr % #origStorage) resetStorage
            modifying (#tx % #subState % #createdContracts) (insert newAddr)

            transfer self newAddr xValue

            pushTrace (FrameTrace newContext)
            next
            vm1 <- get
            pushTo #frames $ Frame
              { context = newContext
              , accountCharge
              , state   = vm1.state { stack = xs }
              , logs    = vm0.logs
              , iterations = vm1.exploration.iterations
              }
            assign (#exploration % #iterations) mempty

            state :: FrameState t <- lift blankState
            assign #state $ state
              { callEnv = state.callEnv
                  { contract = newAddr, codeContract = newAddr, callvalue = xValue, caller = self }
              , code = c
              , gas          = xGas
              , reservoir    = StateGas.child vm1.state.reservoir
              }

-- | Parses a raw Buf into an InitCode
--
-- solidity implements constructor args by appending them to the end of
-- the initcode. we support this internally by treating initCode as a
-- concrete region (initCode) followed by a potentially symbolic region
-- (arguments).
--
-- when constructing a contract that has symbolic constructor args, we
-- need to apply some heuristics to convert the (unstructured) initcode
-- in memory into this structured representation. The (unsound, bad,
-- hacky) way that we do this, is by: looking for the first potentially
-- symbolic byte in the input buffer and then splitting it there into code / data.
parseInitCode :: Expr Buf -> Maybe ContractCode
parseInitCode (ConcreteBuf b) = Just (InitCode b mempty)
parseInitCode buf = if V.null conc
                    then Nothing
                    else Just $ InitCode (BS.pack $ V.toList conc) sym
  where
    conc = Expr.concretePrefix buf
    -- unsafeInto: findIndex will always be positive
    sym = Expr.drop (unsafeInto (V.length conc)) buf

-- | Replace a contract's code, like when CREATE returns
-- from the constructor code.
replaceCode :: Expr EAddr -> ContractCode -> EVM t ()
replaceCode target newCode =
  zoom (#env % #contracts % at target) $
    get >>= \case
      Just now -> case now.code of
        InitCode _ _ ->
          put . Just $
            ((initialContract newCode) :: Contract)
              { balance = now.balance
              , nonce = now.nonce
              , storage = now.storage
              , tStorage = now.tStorage
              }
        RuntimeCode _ ->
          internalError $ "Can't replace code of deployed contract " <> show target
        UnknownCode _ ->
          internalError "Can't replace unknown code"
      Nothing ->
        internalError "Can't replace code of nonexistent contract"

replaceCodeEtch :: Expr EAddr -> ContractCode -> EVM t ()
replaceCodeEtch target newCode =
  zoom (#env % #contracts % at target) $
    get >>= \case
      Just now -> case now.code of
        InitCode _ _ -> internalError "Can't etch code of contract in init code phase"
        RuntimeCode _ -> do
          put . Just $
            ((now :: Contract)
              { code = newCode
              , codehash = hashcode newCode
              , opIxMap = mkOpIxMap newCode
              })
        UnknownCode _ -> internalError "Can't etch unknown code"
      Nothing -> put . Just $ initialContract newCode

replaceCodeOfSelf :: ContractCode -> EVM t ()
replaceCodeOfSelf newCode = do
  vm <- get
  replaceCode vm.state.callEnv.contract newCode

resetState :: VMOps t => EVM t ()
resetState = do
  state <- lift blankState
  modify' $ \vm -> vm { result = Nothing, frames = [], state }

-- | Prepare a new unsigned test call on a reused VM. The supplied gas is
-- an execution budget, not a signed transaction limit with intrinsic costs.
-- Keep path constraints, fresh names, traces and cheatcodes across calls.
resetCallState :: VMOps t => Expr EAddr -> Expr EAddr -> Word64 -> Expr EWord -> (Expr Buf, [Prop]) -> EVM t ()
resetCallState target caller gas value (cd, props) = do
  resetState
  -- Every account (including those on saved cheatcode forks) starts with
  -- its last persistent store as the original for SSTORE and rollback.
  let resetStores :: Contract -> Contract
      resetStores c = c { origStorage = c.storage, tStorage = ConcreteStore mempty }
  modifying (#env % #contracts) (fmap resetStores)
  modifying (#cheats % #forks) (fmap (over (#env % #contracts) (fmap resetStores)))
  modify' $ execState (loadContract target)
  vm <- get
  assign #tx vm.tx
    { toAddr = target
    , value
    , gaslimit = gas
    , txdataFloorGas = 0
    , txBlobHashes = Just []
    , isCreate = False
    , isSystem = False
    , subState = initialSubState vm.tx.origin target vm.block.coinbase False value mempty
    , accountReads = mempty
    , slotReads = mempty
    , txReversion = vm.env.contracts
    }
  assign #burned initialGas
  assign #logs []
  assign (#state % #gas) (toGas gas)
  assign (#state % #callEnv % #caller) caller
  assign (#state % #callEnv % #callvalue) value
  assign (#state % #callEnv % #calldata) cd
  #constraints %= (<> props)
  assign (#exploration % #iterations) mempty
  assign (#exploration % #pathsVisited) mempty
  assign (#exploration % #exploreDepth) 0

-- * VM error implementation

vmError :: VMOps t => EvmError -> EVM t ()
vmError e = case e of
  -- symbolically, e.g. given symbolic arguments it cannot decode: reverting
  -- would make the test pass, so the path is only partially explored
  BadCheatCode msg sel -> whenSymbolicElse
    (do vm <- get; partial $ CheatCodeFailed vm.state.pc vm.state.callEnv.contract sel msg)
    (finishFrame (FrameErrored e))
  _ -> finishFrame (FrameErrored e)

wrap :: Typeable a => [Expr a] -> [SomeExpr]
wrap = fmap SomeExpr

underrun :: VMOps t => EVM t ()
underrun = vmError StackUnderrun

-- | A stack frame can be popped in three ways.
data FrameResult
  = FrameReturned (Expr Buf) -- ^ STOP, RETURN, or no more code
  | FrameReverted (Expr Buf) -- ^ REVERT
  | FrameErrored EvmError -- ^ Any other error
  deriving Show

terminateVMWithError :: VMOps t => EvmError -> EVM t ()
terminateVMWithError err = do
  vm <- get
  case vm.frames of
    [] -> finishFrame (FrameErrored err)
    _ -> do
      finishFrame (FrameErrored err)
      terminateVMWithError err

finishAllFramesAndStop :: VMOps t => EVM t ()
finishAllFramesAndStop = do
  vm <- get
  case vm.frames of
    [] -> finishFrame (FrameReturned mempty)
    _ -> do
      finishFrame (FrameReturned mempty)
      finishAllFramesAndStop

-- | This function defines how to pop the current stack frame in either of
-- the ways specified by 'FrameResult'.
--
-- It also handles the case when the current stack frame is the only one;
-- in this case, we set the final '_result' of the VM execution.
finishFrame :: VMOps t => FrameResult -> EVM t ()
finishFrame how = do
  -- Charge the halt before expectRevert can change the result.
  case how of
    FrameErrored _ -> burnRemainingGas
    _ -> pure ()
  oldVm <- get
  -- The cheat call itself counted as one frame when the expectation was set.
  let internal :: ExpectedRevert -> Bool
      internal e = oldVm.config.allowInternalExpectRevert
        && length oldVm.frames + 1 == e.depth
        && case how of FrameReverted _ -> isJust e.actualReverter; _ -> False
  case oldVm.cheats.expectedRevert of
    Just e
      -- we are back at the start depth (ignoring calls to the cheat address)
      | length oldVm.frames == e.depth || internal e
      , not (poppingCheatFrame oldVm.frames)
      -> do
          assign (#cheats % #expectedRevert) Nothing
          let isCreate = case oldVm.frames of
                Frame { context = CreationContext {} } : _ -> True
                _ -> False
          let
            matchRevert actual reverterAddr = resolve actual (matchExpectedRevert e actual reverterAddr)
            resolve actual = \case
              Match
                -- Roll back a top-level revert before reporting a successful test.
                | null oldVm.frames -> do
                    finishFrameNoExpectation (FrameReverted actual)
                    assign #result (Just (VMSuccess mempty))
                -- if the expected revert occured, then in order to match
                -- foundry, we need to add some sentinel values to the stack
                -- and pretend the actual call/create succeeded.
                | isCreate -> do
                    finishFrameNoExpectation (FrameReverted actual)
                    -- drop the prev return value
                    modifying (#state % #stack) (drop 1)
                    -- add our sentinel
                    pushAddr dummyCreateAddress
                    -- empty returndata
                    assign (#state % #returndata) mempty
                | otherwise -> do
                    -- process the revert with our dummy returndata
                    finishFrameNoExpectation (FrameReverted dummySuccessReturn)
                    -- drop the prev return value
                    modifying (#state % #stack) (drop 1)
                    -- pretend the call succeeded
                    push 1
              Mismatch ->
                finishFrameNoExpectation
                  (FrameReverted (assertionFailedBuf "expected revert did not match"))
              Indeterminate reason
                | internal e, not e.partialMatch, isNothing e.reverter
                , Just expected <- e.reason
                , Just cond <- equalRevertData expected actual ->
                    let finish ok = resolve actual (if ok then Match else Mismatch)
                    in case cond of
                      Lit v -> finish (v /= 0)
                      _ -> branch Nothing cond finish
                | otherwise -> unexpectedSymArg ("expectRevert: " <> reason) [actual]
          case how of
            FrameReverted actual ->
              matchRevert actual $ fromMaybe
                (internalError "expectRevert: missing actualReverter for FrameReverted")
                e.actualReverter
            FrameReturned _ ->
              finishFrameNoExpectation
                (FrameReverted (assertionFailedBuf "expected call did not revert"))
            -- Foundry treats an exceptional halt as a revert with empty data.
            FrameErrored _ ->
              matchRevert mempty (fromMaybe oldVm.state.callEnv.contract e.actualReverter)

      -- we have popped out past the start depth of the expected revert (i.e. returned without a revert occuring)
      | length oldVm.frames < e.depth
      , not (poppingCheatFrame oldVm.frames)
      -> do
          assign (#cheats % #expectedRevert) Nothing
          finishFrameNoExpectation $
            FrameReverted (assertionFailedBuf "expected revert never occurred")
    _ -> finishFrameNoExpectation how
  where
    -- | True when the frame being popped is a cheat-call frame. Such frames
    -- must be ignored by the expectRevert interception, as cheatcode calls are
    -- not checked by `expectRevert`
    poppingCheatFrame (Frame { context = CallContext { target } } : _) = target == cheatCode
    poppingCheatFrame _ = False

-- | No ordering of symbolic GAS readings is sound across a possible
-- state refund. A successful child can repay spill in its caller too.
possibleStateCredit :: EVM t ()
possibleStateCredit = do
  assign (#state % #lastGasReading) Nothing
  assign (#state % #mayRefill) True

-- | The caller is already restored, including its saved reservoir.
-- Success replaces the snapshot with the child's remainder. On failure
-- keep the snapshot and undo any charge made to create the recipient.
settleFrameGas :: VMOps t => FrameResult -> Word64 -> FrameState t -> EVM t ()
settleFrameGas how accountCharge child =
  case how of
    FrameReturned _ -> do
      reclaimGas child.gas
      updateReservoir (\m -> StateGas.merge m child.reservoir)
      when child.mayRefill possibleStateCredit
    FrameReverted _ -> do
      reclaimGas child.gas
      creditGas child.reservoir.spill
      refundStateGas accountCharge
    FrameErrored _ -> refundStateGas accountCharge

-- | The non-interception body of finishFrame
finishFrameNoExpectation :: VMOps t => FrameResult -> EVM t ()
finishFrameNoExpectation how = do
  oldVm <- get
  let halt = assign #result . Just $ case how of
        FrameReturned output -> VMSuccess output
        FrameReverted buffer -> VMFailure (Revert buffer)
        FrameErrored e       -> VMFailure e

  case oldVm.frames of
    [] -> halt >> finalize

    -- Speculation must stop before copying return data or executing the caller.
    -- Restoring the VM cannot undo writes to the caller's mutable memory.
    _ : remainingFrames | oldVm.exploration.mergeState.msActive -> do
      assign #frames remainingFrames
      halt

    -- Are there some remaining frames?
    nextFrame : remainingFrames -> do

      -- Insert a debug trace.
      insertTrace $ case how of
        FrameReturned output -> ReturnTrace output nextFrame.context
        FrameReverted e -> ErrorTrace (Revert e)
        FrameErrored e -> ErrorTrace e
      -- Pop to the previous level of the debug trace stack.
      popTrace

      -- Pop the top frame.
      assign #frames remainingFrames
      -- Install the state of the frame to which we shall return.
      assign #state nextFrame.state
      settleFrameGas how nextFrame.accountCharge oldVm.state
      assign (#exploration % #iterations) nextFrame.iterations

      -- Now dispatch on whether we were creating or calling,
      -- and whether we shall return, revert, or internalError(six cases).
      case nextFrame.context of

        -- Were we calling?
        CallContext _ _ outOffset outSize _ _ _ reversion subState' -> do

          let
            revertContracts = assign (#env % #contracts) reversion
            revertSubstate  = assign (#tx % #subState) subState' >> assign #logs nextFrame.logs

          case how of
            -- Case 1: Returning from a call?
            FrameReturned output -> do
              assign (#state % #returndata) output
              copyCallBytesToMemory output outSize outOffset
              push 1

            -- Case 2: Reverting during a call?
            FrameReverted output -> do
              revertContracts
              revertSubstate
              assign (#state % #returndata) output
              copyCallBytesToMemory output outSize outOffset
              push 0

            -- Case 3: Error during a call?
            FrameErrored _ -> do
              revertContracts
              revertSubstate
              assign (#state % #returndata) mempty
              push 0
        -- Or were we creating?
        CreationContext _ _ reversion subState' -> do
          creator <- use (#state % #callEnv % #contract)
          let
            createe = oldVm.state.callEnv.contract
            revertContracts = assign (#env % #contracts) reversion'
            revertSubstate  = assign (#tx % #subState) subState' >> assign #logs nextFrame.logs

            -- persist the nonce through the reversion
            reversion' = (Map.adjust (over #nonce (fmap ((+) 1))) creator) reversion

          case how of
            -- Case 4: Returning during a creation?
            FrameReturned output -> do
              let onContractCode contractCode = do
                    replaceCode createe contractCode
                    assign (#state % #returndata) mempty
                    pushAddr createe
              case output of
                ConcreteBuf bs ->
                  onContractCode $ RuntimeCode (ConcreteRuntimeCode bs)
                _ ->
                  case Expr.toList output of
                    Nothing -> partial $
                      UnexpectedSymbolicArg
                        oldVm.state.pc
                        oldVm.state.callEnv.contract
                        (getOpName oldVm.state)
                        "runtime code cannot have an abstract length"
                        (wrap [output])
                    Just newCode -> do
                      onContractCode $ RuntimeCode (SymbolicRuntimeCode newCode)

            -- Case 5: Reverting during a creation?
            FrameReverted output -> do
              revertContracts
              revertSubstate
              assign (#state % #returndata) output
              push 0

            -- Case 6: Error during a creation?
            FrameErrored _ -> do
              revertContracts
              revertSubstate
              assign (#state % #returndata) mempty
              push 0


-- * Memory helpers

accessUnboundedMemoryRange
  :: VMOps t => Word64
  -> Word64
  -> EVM t ()
  -> EVM t ()
accessUnboundedMemoryRange _ 0 continue = continue
accessUnboundedMemoryRange f l continue = do
  frame <- gets (.state)
  let m0 = frame.memorySize
      -- Force the new size so later accesses don't retain this frame.
      !m1 = 32 * ceilDiv (max m0 (f + l)) 32
  if m1 == m0 && isNothing frame.symMemorySize
    then continue
    else do
      fees <- gets (.block.schedule)
      burn (memoryCost fees m1 - memoryCost fees m0) $ do
        assign (#state % #memorySize) m1
        modifying' (#state % #symMemorySize) (fmap (Expr.max (Lit (into m1))))
        continue

accessMemoryRange
  :: VMOps t
  => Expr EWord
  -> Expr EWord
  -> EVM t ()
  -> EVM t ()
accessMemoryRange _ (Lit 0) continue = continue
accessMemoryRange (Lit offs) (Lit sz) continue = accessLiteralMemoryRange offs sz continue
-- e.g. an address pushed by CREATE or CALLER is a WAddr, not a Lit
accessMemoryRange offs sz continue
  | Just o <- lit offs, Just s <- lit sz = accessMemoryRange (Lit o) (Lit s) continue
  where
    lit = \case
      Lit w -> Just w
      WAddr (LitAddr a) -> Just (into a)
      _ -> Nothing
-- we just ignore gas if we get symbolic inputs
accessMemoryRange offs sz continue = do
  m0 <- gets (.state.memorySize)
  let grown cur = ITE (Expr.iszero sz) cur $
        Expr.max cur (Expr.mul (Lit 32) (Expr.div (Expr.add (Expr.add offs sz) (Lit 31)) (Lit 32)))
  modifying' (#state % #symMemorySize) (Just . grown . fromMaybe (Lit (into m0)))
  continue

accessLiteralMemoryRange :: VMOps t => W256 -> W256 -> EVM t () -> EVM t ()
accessLiteralMemoryRange offs sz continue =
  case (,) <$> toWord64 offs <*> toWord64 sz of
    Nothing -> vmError IllegalOverflow
    Just (offs64, sz64) ->
      if offs64 + sz64 < sz64
        then vmError IllegalOverflow
        else if offs64 >= memoryAccessLimit || sz64 >= memoryAccessLimit
             then vmError IllegalOverflow
             else accessUnboundedMemoryRange offs64 sz64 continue

accessMemoryWord
  :: VMOps t => Expr EWord -> EVM t () -> EVM t ()
accessMemoryWord x = accessMemoryRange x (Lit 32)

copyBytesToMemory
  :: VMOps t => Expr Buf -> Expr EWord -> Expr EWord -> Expr EWord -> EVM t ()
copyBytesToMemory bs size srcOffset memOffset
  -- source bytes past 2^256 read as zero, but CopySlice indices wrap around to the start of bs
  | Lit s <- srcOffset, Lit sz <- size, s /= 0, sz > 0 - s = do
      let k = 0 - s
      copyBytesToMemory mempty (Lit (sz - k)) (Lit 0) (Expr.add memOffset (Lit k))
      copyBytesToMemory bs (Lit k) srcOffset memOffset
  -- a symbolic offset may wrap too: then read from just below 2^256, past the end of any buffer
  | Lit sz <- size, sz > 0, wraps <- Expr.lt (Lit (0 - sz)) srcOffset, wraps /= Lit 0 =
      copyNoWrap (ITE wraps (Lit (0 - sz)) srcOffset)
  | (case size of Lit _ -> False; _ -> True), srcOffset /= Lit 0
  , wraps <- Expr.lt (Expr.add srcOffset size) srcOffset, wraps /= Lit 0 =
      copyNoWrap (ITE wraps (Expr.sub (Lit 0) size) srcOffset)
  | otherwise = copyNoWrap srcOffset
  where
    copyNoWrap off =
      if size == Lit 0 then noop
      else do
        gets (.state.memory) >>= \case
          ConcreteMemory mem ->
            case (bs, size, off, memOffset) of
              (ConcreteBuf b, Lit size', Lit off', Lit memOffset') -> do
                let src =
                      if off' >= unsafeInto (BS.length b) then
                        BS.replicate (unsafeInto size') 0
                      else
                        BS.take (unsafeInto size') $
                        padRight (unsafeInto size') $
                        BS.drop (unsafeInto off') b

                writeMemory mem (unsafeInto memOffset') src
              _ -> do
                -- copy out and move to symbolic memory
                buf <- freezeMemory mem
                setMemoryExpression (copySlice off memOffset size bs buf)
          SymbolicMemory mem ->
            assign (#state % #memory) $ SymbolicMemory $ copySlice off memOffset size bs mem

copyCallBytesToMemory
  :: VMOps t => Expr Buf -> Expr EWord -> Expr EWord -> EVM t ()
copyCallBytesToMemory _ (Lit 0) _ = pure ()
copyCallBytesToMemory bs size yOffset =
  copyBytesToMemory bs (Expr.min size (bufLength bs)) (Lit 0) yOffset

readMemory :: Expr EWord -> Expr EWord -> EVM t (Expr Buf)
readMemory offset' size' = do
  vm <- get
  case vm.state.memory of
    ConcreteMemory mem -> do
      case (offset', size') of
        (Lit offset, Lit size) -> do
          let memSize :: Word64 = unsafeInto (VS.Mutable.length mem)
          if size > Expr.maxBytes ||
             offset + size > Expr.maxBytes ||
             offset >= into memSize then
            -- reads past memory are all zeros
            pure $ ConcreteBuf $ BS.replicate (unsafeInto size) 0
          else do
            let pastEnd = (unsafeInto offset + unsafeInto size) - unsafeInto memSize
            let fromMemSize = if pastEnd > 0 then unsafeInto size - pastEnd else unsafeInto size

            buf <- VS.freeze $ VS.Mutable.slice (unsafeInto offset) fromMemSize mem
            let dataFromMem = vectorToByteString buf
            pure $ ConcreteBuf $ dataFromMem <> BS.replicate pastEnd 0
        _ -> do
          buf <- freezeMemory mem
          pure $ copySlice offset' (Lit 0) size' buf mempty
    SymbolicMemory mem ->
      pure $ copySlice offset' (Lit 0) size' mem mempty

-- * Tracing

withTraceLocation :: TraceData -> EVM t Trace
withTraceLocation x = do
  vm <- get
  -- lazily, every trace would keep the whole VM it was made in alive
  let !this = fromJust $ currentContract vm
      !opIx = fromMaybe 0 $ this.opIxMap VS.!? vm.state.pc
  pure Trace
    { tracedata = x
    , contract = this
    , opIx
    }

pushTrace :: TraceData -> EVM t ()
pushTrace x = do
  trace <- withTraceLocation x
  modifying #traces $
    \t -> Zipper.children $ Zipper.insert (Node trace []) t

insertTrace :: TraceData -> EVM t ()
insertTrace x = do
  trace <- withTraceLocation x
  modifying #traces $
    \t -> Zipper.nextSpace $ Zipper.insert (Node trace []) t

popTrace :: EVM t ()
popTrace =
  modifying #traces $
    \t -> case Zipper.parent t of
            Nothing -> internalError "internal internalError(trace root)"
            Just t' -> Zipper.nextSpace t'

zipperRootForest :: Zipper.TreePos Zipper.Empty a -> Forest a
zipperRootForest z =
  case Zipper.parent z of
    Nothing -> Zipper.toForest z
    Just z' -> zipperRootForest (Zipper.nextSpace z')

traceForest :: VM t -> Forest Trace
traceForest vm = zipperRootForest vm.traces

traceForest' :: Expr End -> Forest Trace
traceForest' (Success _ (TraceContext f _ _) _ _) = f
traceForest' (Partial _ (TraceContext f _ _) _) = f
traceForest' (Failure _ (TraceContext f _ _) _) = f
traceForest' (GVar {}) = internalError"Internal Error: Unexpected GVar"

traceContext :: Expr End -> TraceContext
traceContext (Success _ c _ _) = c
traceContext (Partial _ c _) = c
traceContext (Failure _ c _) = c
traceContext (GVar {}) = internalError"Internal Error: Unexpected GVar"

traceLog :: Expr EWord -> Expr Buf -> [Expr EWord] -> EVM t ()
traceLog addr bytes topics = do
  trace <- withTraceLocation (EventTrace addr bytes topics)
  modifying #traces $
    \t -> Zipper.nextSpace (Zipper.insert (Node trace []) t)

-- * Stack manipulation

-- | The top operands of a stack as expressions, then the rest of the stack
pattern Args1 :: StackWord w => Expr EWord -> [w] -> [w]
pattern Args1 a xs <- (asExprWord -> a) : xs
pattern Args2 :: StackWord w => Expr EWord -> Expr EWord -> [w] -> [w]
pattern Args2 a b xs <- (asExprWord -> a) : (asExprWord -> b) : xs
pattern Args3 :: StackWord w => Expr EWord -> Expr EWord -> Expr EWord -> [w] -> [w]
pattern Args3 a b c xs <- (asExprWord -> a) : (asExprWord -> b) : (asExprWord -> c) : xs
pattern Args4 :: StackWord w => Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> [w] -> [w]
pattern Args4 a b c d xs <- (asExprWord -> a) : (asExprWord -> b) : (asExprWord -> c) : (asExprWord -> d) : xs
pattern Args5 :: StackWord w => Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> [w] -> [w]
pattern Args5 a b c d e xs <- (asExprWord -> a) : (asExprWord -> b) : (asExprWord -> c) : (asExprWord -> d) : (asExprWord -> e) : xs
pattern Args6 :: StackWord w => Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> [w] -> [w]
pattern Args6 a b c d e f xs <- (asExprWord -> a) : (asExprWord -> b) : (asExprWord -> c) : (asExprWord -> d) : (asExprWord -> e) : (asExprWord -> f) : xs
pattern Args7 :: StackWord w => Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord -> [w] -> [w]
pattern Args7 a b c d e f g xs <- (asExprWord -> a) : (asExprWord -> b) : (asExprWord -> c) : (asExprWord -> d) : (asExprWord -> e) : (asExprWord -> f) : (asExprWord -> g) : xs
{-# COMPLETE Args1, [] #-}

pushOperand :: Operand t -> EVM t ()
pushOperand x = modifying' (#state % #stack) (x :)

exprStackOp1 :: (?op :: Word8, VMOps t) => Word64 -> (Expr EWord -> Expr EWord) -> EVM t ()
exprStackOp1 cost f = stackOp1 cost (fromExprWord . f . asExprWord)

push :: VMOps t => W256 -> EVM t ()
push = pushOperand . literalWord

pushSym :: VMOps t => Expr EWord -> EVM t ()
pushSym = pushOperand . fromExprWord

pushAddr :: VMOps t => Expr EAddr -> EVM t ()
pushAddr (LitAddr x) = push (into x)
pushAddr x@(SymAddr _) = pushSym (WAddr x)
pushAddr (GVar _) = internalError "Unexpected GVar"

-- | A missing immediate reads as zero. A constructor argument immediately
-- following the last opcode is still part of the bytecode, not padding.
stackImmediate :: ContractCode -> Int -> Expr Byte
stackImmediate code pc = case code of
  UnknownCode _ -> internalError "Cannot execute unknown code"
  InitCode bs args -> maybe (readByte (Lit 0) args) LitByte (BS.indexMaybe bs (pc + 1))
  RuntimeCode (ConcreteRuntimeCode bs) -> LitByte (fromMaybe 0 (BS.indexMaybe bs (pc + 1)))
  RuntimeCode (SymbolicRuntimeCode bs) -> fromMaybe (LitByte 0) (bs V.!? (pc + 1))

-- | EIP-8024 charges before validating the immediate or checking the stack.
stackAccess :: (?op :: Word8, VMOps t) => FrameState t -> EVM t ()
stackAccess state = case maybeLitByteSimp imm of
  Nothing -> unexpectedSymArgW "symbolic stack immediate" imm
  Just x -> case getOpWithImmediate ?op x of
    OpDupN n -> case preview (ix (into n - 1)) state.stack of
      Nothing -> underrun
      Just y -> limitStack 1 $ next >> pushOperand y
    OpSwapN n -> exchange 0 (into n)
    OpExchange n m -> exchange (into n) (into m)
    _ -> vmError (UnrecognizedOpcode ?op)
  where
    imm = stackImmediate state.code state.pc
    exchange n m
      | (before, a:rest) <- splitAt n state.stack
      , (middle, b:after) <- splitAt (m - n - 1) rest = do
          next
          assign' (#state % #stack) (before ++ b : middle ++ a : after)
      | otherwise = underrun

stackOp1
  :: (?op :: Word8, VMOps t)
  => Word64
  -> (Operand t -> Operand t)
  -> EVM t ()
stackOp1 cost f =
  use (#state % #stack) >>= \case
    x:xs ->
      burn cost $ do
        next
        let !y = finishWord (f x)
        assign' (#state % #stack) $ y : xs
    _ ->
      underrun

stackOp2
  :: (?op :: Word8, VMOps t)
  => Word64
  -> (Operand t -> Operand t -> Operand t)
  -> EVM t ()
stackOp2 cost f =
  use (#state % #stack) >>= \case
    x:y:xs ->
      burn cost $ do
        next
        assign' (#state % #stack) $ finishWord (f x y) : xs
    _ ->
      underrun

stackOp3
  :: (?op :: Word8, VMOps t)
  => Word64
  -> (Operand t -> Operand t -> Operand t -> Operand t)
  -> EVM t ()
stackOp3 cost f =
  use (#state % #stack) >>= \case
    x:y:z:xs ->
      burn cost $ do
      next
      assign' (#state % #stack) $ finishWord (f x y z) : xs
    _ ->
      underrun

-- * Bytecode data functions

concreteJump :: W256 -> [W256] -> EVM Concrete ()
concreteJump target xs = case toWord64 target of
  Just n | n <= fromIntegral (maxBound :: Int) -> checkJump (fromIntegral n) xs
  _ -> vmError BadJumpDestination

checkJump :: VMOps t => Int -> [Operand t] -> EVM t ()
checkJump x xs = noJumpIntoInitData x $ do
  vm <- get
  case vm.state.code of
    -- An undecodable opcode may mask a later JUMPDEST as PUSH data.
    RuntimeCode (SymbolicRuntimeCode ops)
      | Just contract <- currentContract vm, x >= VS.length contract.opIxMap
      , Just b <- ops V.!? x, maybe True (== 0x5b) (maybeLitByteSimp b) ->
          partial $ JumpIntoSymbolicCode vm.state.pc vm.state.callEnv.contract x
    _ | isValidJumpDest vm x -> do
          assign' (#state % #stack) xs
          assign' (#state % #pc) x
      | otherwise -> vmError BadJumpDestination

-- fails with partial if we're trying to jump into the symbolic region of an `InitCode`
noJumpIntoInitData :: VMOps t => Int -> EVM t () -> EVM t ()
noJumpIntoInitData idx cont = do
  vm <- get
  case vm.state.code of
    -- init code is totally concrete, so we don't return partial if we're
    -- jumping beyond the range of `ops`
    InitCode _ (ConcreteBuf "") -> cont
    -- init code has a symbolic region, so check if we're trying to jump into
    -- the symbolic region and return partial if we are
    InitCode ops _ -> if idx >= BS.length ops
                      then partial $ JumpIntoSymbolicCode vm.state.pc vm.state.callEnv.contract idx
                      else cont
    -- we're not executing init code, so nothing to check here
    _ -> cont

isValidJumpDest :: VM t -> Int -> Bool
isValidJumpDest vm x = let
    code = vm.state.code
    self = vm.state.callEnv.codeContract
    contract = fromMaybe
      (internalError "self not found in current contracts")
      (Map.lookup self vm.env.contracts)
    op = case code of
      UnknownCode _ -> internalError "Cannot analyze jumpdests for unknown code"
      InitCode ops _ -> BS.indexMaybe ops x
      RuntimeCode (ConcreteRuntimeCode ops) -> BS.indexMaybe ops x
      RuntimeCode (SymbolicRuntimeCode ops) -> ops V.!? x >>= maybeLitByteSimp
  in case op of
       Nothing -> False
       Just b -> 0x5b == b && isOpStart contract.opIxMap x

-- | Data shares its instruction's index. Grouping EIP-8024 immediates
-- preserves PUSH-only JUMPDEST analysis: a valid immediate can be neither
-- JUMPDEST nor PUSH, and an invalid one starts a new instruction.
isOpStart :: VS.Vector Int -> Int -> Bool
isOpStart opIxMap i = case opIxMap VS.!? i of
  Nothing -> False
  Just opIx -> i == 0 || VS.unsafeIndex opIxMap (i - 1) /= opIx

opSize :: Word8 -> Int
opSize x = 1 + opDataSize x (Just 0)

--  i of the resulting vector contains the operation index for
-- the program counter value i.  This is needed because source map
-- entries are per operation, not per byte.
mkOpIxMap :: ContractCode -> VS.Vector Int
mkOpIxMap (UnknownCode _) = internalError "Cannot build opIxMap for unknown code"
mkOpIxMap (InitCode conc _) = mkConcreteOpIxMap conc
mkOpIxMap (RuntimeCode (ConcreteRuntimeCode ops)) = mkConcreteOpIxMap ops
mkOpIxMap (RuntimeCode (SymbolicRuntimeCode ops)) = VS.create $ do
  v <- VS.Mutable.new (V.length ops)
  let byte i = ops V.!? i >>= maybeLitByteSimp
      go !i !j = case byte i of
        -- From a symbolic opcode onwards the boundaries are unknown.
        Nothing -> pure (VS.Mutable.take i v)
        Just b -> do
          let size = 1 + opDataSize b (byte (i + 1))
              len = min size (V.length ops - i)
          VS.Mutable.set (VS.Mutable.slice i len v) j
          go (i + len) (j + 1)
  go 0 0

mkConcreteOpIxMap :: ByteString -> VS.Vector Int
mkConcreteOpIxMap bs = VS.create $ do
  let !len = BS.length bs
  v <- VS.Mutable.new len
  let go !dataBytesLeft !i !j
        | i >= len = pure ()
        | otherwise = do
            -- Both buffers have length len, and 0 <= i < len here.
            let x = BS.Unsafe.unsafeIndex bs i
            VS.Mutable.unsafeWrite v i j
            case dataBytesLeft of
              0 | n <- opDataSize x (BS.indexMaybe bs (i + 1)), n > 0 ->
                    go n (i + 1) j
                | otherwise -> go 0 (i + 1) (j + 1)
              1 -> go 0 (i + 1) (j + 1)
              n -> go (n - 1) (i + 1) j
  go 0 0 0
  pure v


vmOpIx :: VM t -> Maybe Int
vmOpIx vm =
  do self <- currentContract vm
     self.opIxMap VS.!? vm.state.pc

-- * Gas cost calculation helpers

concreteModexpGasFee :: ByteString -> Word64
concreteModexpGasFee input =
  let (lenb, lene, lenm) = parseModexpLength input
      -- EIP-7823: Cap input lengths at 1024 bytes (8192 bits)
      -- If any length exceeds this, the precompile will fail
      -- and consume all provided gas
      eip7823Limit :: W256
      eip7823Limit = 1024
  in if lenb > eip7823Limit || lene > eip7823Limit || lenm > eip7823Limit
     then 0  -- EIP-7823: limits exceeded, gas cost is 0 (precompileFail will consume all gas)
     else
       let ez = isZero (96 + lenb) lene input
           e' = word $ LS.toStrict $ lazySlice (96 + lenb) (min 32 lene) input
           maxLength :: Word64
           maxLength = unsafeInto $ max lenb lenm
           nwords :: Word64
           nwords = ceilDiv maxLength 8
           -- Check for overflow in nwords * nwords calculation
           multiplicationComplexity :: Word64
           multiplicationComplexity
             | maxLength <= 32 = 16
             | nwords > 0xFFFFFFFF = maxBound  -- nwords^2 would overflow
             | otherwise = let nw2 = nwords * nwords
                           in if nw2 > maxBound `div` 2
                              then maxBound
                              else 2 * nw2
           lene64 :: Word64
           lene64 = unsafeInto lene
           iterCount' :: Word64
           iterCount' | lene <= 32 && ez = 0
                      | lene <= 32 = unsafeInto (log2 e')
                      | e' == 0 = 16 * (lene64 - 32)
                      | otherwise = unsafeInto (log2 e') + 16 * (lene64 - 32)
           iterCount = max iterCount' 1
           -- Check for overflow in final multiplication
           result = if multiplicationComplexity == maxBound
                    then maxBound
                    else if iterCount > maxBound `div` multiplicationComplexity
                         then maxBound
                         else multiplicationComplexity * iterCount
       in max 500 result

-- Gas cost of precompiles
costOfPrecompile :: FeeSchedule Word64 -> Addr -> Expr Buf -> Word64
costOfPrecompile (FeeSchedule {..}) precompileAddr input =
  let errorDynamicSize = internalError "precompile input cannot have a dynamic size"
      inputLen = case input of
                   ConcreteBuf bs -> unsafeInto $ BS.length bs
                   AbstractBuf _ -> errorDynamicSize
                   buf -> case bufLength buf of
                            Lit l -> unsafeInto l -- TODO: overflow
                            _ -> errorDynamicSize
  in case precompileAddr of
    -- ECRECOVER
    0x1 -> 3000
    -- SHA2-256
    0x2 -> (((inputLen + 31) `div` 32) * 12) + 60
    -- RIPEMD-160
    0x3 -> (((inputLen + 31) `div` 32) * 120) + 600
    -- IDENTITY
    0x4 -> (((inputLen + 31) `div` 32) * 3) + 15
    -- MODEXP
    0x5 -> case input of
             ConcreteBuf i -> concreteModexpGasFee i
             _ -> internalError "Unsupported symbolic modexp gas calc "
    -- ECADD
    0x6 -> g_ecadd
    -- ECMUL
    0x7 -> g_ecmul
    -- ECPAIRING
    0x8 -> (inputLen `div` 192) * g_pairing_point + g_pairing_base
    -- BLAKE2
    0x9 -> case input of
             ConcreteBuf i -> g_fround * (unsafeInto $ asInteger $ lazySlice 0 4 i)
             _ -> internalError "Unsupported symbolic blake2 gas calc"
    0x0a -> g_point_evaluation
    0x0b -> g_bls_g1add
    0x0c -> Fees.blsMsmCost Fees.blsG1MsmDiscountTable g_bls_g1msm_base (inputLen `div` 160)
    0x0d -> g_bls_g2add
    0x0e -> Fees.blsMsmCost Fees.blsG2MsmDiscountTable g_bls_g2msm_base (inputLen `div` 288)
    0x0f -> g_bls_pairing_base + g_bls_pairing_point * (inputLen `div` 384)
    0x10 -> g_bls_map_fp_to_g1
    0x11 -> g_bls_map_fp2_to_g2
    -- P256VERIFY
    0x100 -> g_p256_verify
    _ -> internalError $ "unimplemented precompiled contract " ++ show precompileAddr

-- Gas cost of memory expansion
memoryCost :: FeeSchedule Word64 -> Word64 -> Word64
memoryCost FeeSchedule{..} byteCount =
  let
    wordCount = ceilDiv byteCount 32
    linearCost = g_memory * wordCount
    quadraticCost = div (wordCount * wordCount) 512
  in
    linearCost + quadraticCost

hashcode :: ContractCode -> Expr EWord
hashcode (UnknownCode a) = CodeHash a
hashcode (InitCode ops args) = keccak $ (ConcreteBuf ops) <> args
hashcode (RuntimeCode (ConcreteRuntimeCode ops)) = keccak (ConcreteBuf ops)
hashcode (RuntimeCode (SymbolicRuntimeCode ops)) = keccak . Expr.fromList $ ops

-- | The length of the code ignoring any constructor args.
-- This represents the region that can contain executable opcodes
opslen :: ContractCode -> Int
opslen (UnknownCode _) = internalError "Cannot produce concrete opslen for unknown code"
opslen (InitCode ops _) = BS.length ops
opslen (RuntimeCode (ConcreteRuntimeCode ops)) = BS.length ops
opslen (RuntimeCode (SymbolicRuntimeCode ops)) = length ops

-- | The length of the code including any constructor args.
-- This can return an abstract value
codelen :: ContractCode -> Expr EWord
codelen (UnknownCode a) = CodeSize a
codelen c@(InitCode {}) = case toBuf c of
  Just b -> bufLength b
  Nothing -> internalError "impossible"
-- these are never going to be negative so unsafeInto is fine here
codelen (RuntimeCode (ConcreteRuntimeCode ops)) = Lit . unsafeInto $ BS.length ops
codelen (RuntimeCode (SymbolicRuntimeCode ops)) = Lit . unsafeInto $ length ops

toBuf :: ContractCode -> Maybe (Expr Buf)
toBuf (UnknownCode _) = Nothing
toBuf (InitCode ops args) = Just $ ConcreteBuf ops <> args
toBuf (RuntimeCode (ConcreteRuntimeCode ops)) = Just $ ConcreteBuf ops
toBuf (RuntimeCode (SymbolicRuntimeCode ops)) = Just $ Expr.fromList ops

codeloc :: EVM t CodeLocation
codeloc = do
  vm <- get
  pure (vm.state.callEnv.contract, vm.state.pc)

createAddress :: Expr EAddr -> Maybe W64 -> EVM t (Expr EAddr)
createAddress (LitAddr a) (Just n) = pure $ Concrete.createAddress a n
createAddress (GVar _) _ = internalError "Unexpected GVar"
-- a symbolic deployer's new address is named by what determines it, so that
-- programs compared for equivalence get the same address only for the same nonce
createAddress (SymAddr d) (Just n) = pure $ SymAddr ("create-" <> d <> "-" <> pack (show (fromIntegral n :: Integer)))
createAddress _ _ = freshSymAddr

create2Address :: Expr EAddr -> W256 -> ByteString -> EVM t (Expr EAddr)
create2Address (LitAddr a) s b = pure $ Concrete.create2Address a s b
create2Address (SymAddr d) s b = pure $ SymAddr ("create2-" <> d <> "-" <> pack (bsToHex derived))
  where derived = BS.drop 12 $ word256Bytes $ keccak' (word256Bytes s <> word256Bytes (keccak' b))
create2Address (GVar _) _ _ = internalError "Unexpected GVar"

freshSymAddr :: EVM t (Expr EAddr)
freshSymAddr = do
  modifying' (#env % #freshAddresses) (+ 1)
  n <- use (#env % #freshAddresses)
  pure $ SymAddr ("freshSymAddr" <> (pack $ show n))

isPrecompileAddr' :: Addr -> Bool
isPrecompileAddr' 0x100 = True
isPrecompileAddr' x = 0x0 < x && x <= 0x11

isPrecompileAddr :: Expr EAddr -> Bool
isPrecompileAddr = \case
  LitAddr a -> isPrecompileAddr' a
  SymAddr _ -> False
  GVar _ -> internalError "Unexpected GVar"

-- * Arithmetic

ceilDiv :: (Num a, Integral a) => a -> a -> a
ceilDiv m n = div (m + n - 1) n

allButOne64th :: (Num a, Integral a) => a -> a
allButOne64th n = n - div n 64

log2 :: FiniteBits b => b -> Int
log2 x = finiteBitSize x - 1 - countLeadingZeros x

writeMemory :: MutableMemory -> Int -> ByteString -> EVM t ()
writeMemory memory offset buf = do
  memory' <- expandMemory memory (offset + BS.length buf)
  -- Memory snapshots use 'freeze', so the immutable source cannot alias memory'.
  VS.copy (VS.Mutable.slice offset (BS.length buf) memory') (byteStringToVector buf)

-- Read past the backing buffer as zero without growing it.
readConcreteMemoryWord :: MutableMemory -> W256 -> ST RealWorld W256
readConcreteMemoryWord mem offset
  | Just bytes <- Memory.wordSlice mem offset = Memory.readWord bytes
  | offset >= fromIntegral (VS.Mutable.length mem) = pure 0
  | otherwise = do
      prefix <- VS.freeze (VS.Mutable.drop (unsafeInto offset) mem)
      pure $ word $ padRight 32 $ vectorToByteString prefix

-- The opcode has already checked and charged for this literal memory range.
writeConcreteMemoryWord :: MutableMemory -> W256 -> W256 -> EVM t ()
writeConcreteMemoryWord mem offset value
  | Just bytes <- Memory.wordSlice mem offset = lift $ Memory.writeWord bytes value
writeConcreteMemoryWord mem offset value = do
  let off = unsafeInto offset
  buf <- expandMemory mem (off + 32)
  lift $ Memory.writeWord (VS.Mutable.slice off 32 buf) value

expandMemory :: MutableMemory -> Int -> EVM t MutableMemory
expandMemory memory requiredSize = do
  let currentSize = VS.Mutable.length memory
  let toAlloc = requiredSize - currentSize
  if toAlloc > 0 then do
    -- As grow does a larger *copy* of the vector on a new place,
    -- we double the vector size to avoid the performance impact
    -- that would happen with repeated small expansion operations.
    let growthFactor = 2
    let targetSize = requiredSize * growthFactor
    -- Always grow at least 8k
    let toGrow = max 8192 $ targetSize - currentSize
    memory' <- VS.Mutable.grow memory toGrow
    assign (#state % #memory) (ConcreteMemory memory')
    pure memory'
  else
    pure memory

freezeMemory :: MutableMemory -> EVM t (Expr Buf)
freezeMemory memory = ConcreteBuf <$> lift (memoryBytes memory)

-- | Without the zeros past the last written byte, which a 'ConcreteBuf' reads
-- anyway: memory grows by doubling, at least 8k at a time
memoryBytes :: MutableMemory -> ST RealWorld ByteString
memoryBytes memory = do
  let used i
        | i < 0 = pure 0
        | otherwise = VS.Mutable.unsafeRead memory i >>= \b -> if b /= 0 then pure (i + 1) else used (i - 1)
  n <- used (VS.Mutable.length memory - 1)
  vectorToByteString <$> VS.freeze (VS.Mutable.slice 0 n memory)


instance VMOps Symbolic where
  accessStackMemory offset size = accessMemoryRange offset (Lit (into size))

  loadMemoryWord offset = do
    memory <- gets (.state.memory)
    case (memory, offset) of
      (ConcreteMemory mem, Lit i) -> Lit <$> lift (readConcreteMemoryWord mem i)
      _ -> Expr.readWord (Lit 0) <$> readMemory offset (Lit 32)

  storeMemoryWord offset value = gets (.state.memory) >>= \case
    ConcreteMemory mem -> case value of
      Lit w | Lit i <- offset -> writeConcreteMemoryWord mem i w
      Lit w -> copyBytesToMemory (ConcreteBuf (word256Bytes w)) (Lit 32) (Lit 0) offset
      _ -> freezeMemory mem >>= setMemoryExpression . writeWord offset value
    SymbolicMemory buf -> setMemoryExpression (writeWord offset value buf)

  storeMemoryByte offset value = do
    let byte = indexWord (Lit 31) value
    gets (.state.memory) >>= \case
      ConcreteMemory mem -> case byte of
        LitByte b -> copyBytesToMemory (ConcreteBuf (BS.singleton b)) (Lit 1) (Lit 0) offset
        _ -> freezeMemory mem >>= setMemoryExpression . writeByte offset byte
      SymbolicMemory buf -> setMemoryExpression (writeByte offset byte buf)

  setMemoryExpression = assign (#state % #memory) . SymbolicMemory

  burn' _ continue = continue
  capCallGas _ _ = ()
  forwardGas _ continue = continue
  reclaimGas _ = pure ()
  burnExp _ continue = continue
  burnSha3 _ continue = continue
  burnCalldatacopy _ continue = continue
  burnCodecopy _ continue = continue
  burnExtcodecopy _ _ continue = continue
  burnReturndatacopy _ continue = continue
  burnLog _ _ continue = continue

  defaultSlotNumber = SlotNumber
  initialGas = ()
  ensureGas _ continue = continue
  gasTryFrom _ = Right ()
  grantCall _ _ _ _ continue = continue 0 ()
  creditGas _ = pure ()
  payRefunds = pure ()
  pushGas = do
    modifying' (#env % #freshGasVals) (+ 1)
    n <- use (#env % #freshGasVals)
    let g = Expr.Gas "" n
    -- GAS readings decrease between possible state credits.
    prev <- use (#state % #lastGasReading)
    mapM_ (\p -> pushTo #constraints (PGT p g)) prev
    assign (#state % #lastGasReading) (Just g)
    pushSym g
  enoughGas _ _ = True
  subGas _ _ = ()
  toGas _ = ()
  gasWord _ = Nothing
  whenSymbolicElse a _ = a

  partial e = assign #result $ Just (Unfinished e)
  branch depthLimit cond continue = do
    loc <- codeloc
    pathconds <- use #constraints
    vm <- get
    query $ PleaseAskSMT cond (pathconds <> Preimages.recordedProps vm.keccakPreImgs) (runBothPaths loc vm.exploration.exploreDepth)
    where
      runBothPaths loc _ (Case v) = do
        assign #result Nothing
        let condSimp = Expr.simplify cond
        pushTo #constraints $ if v then Expr.simplifyProp (Lit 0 ./= condSimp)
                                   else Expr.simplifyProp (Lit 0 .== condSimp)
        iteration <- maybe 0 (.visits) <$> use (#exploration % #iterations % at loc)
        stack <- use (#state % #stack)
        assign (#exploration % #pathsVisited % at (loc, iteration)) (Just v)
        depth <- use (#exploration % #exploreDepth)
        assign (#exploration % #iterations % at loc) (Just (BranchVisit (iteration + 1) stack depth))
        continue v
      -- ends like a failed vm.assume: the leaf is skipped without a solver query
      runBothPaths _ _ Infeasible = do
        pushTo #constraints (PBool False)
        terminateVMWithError AssumeCheatFailed
      -- Both paths are possible
      runBothPaths loc exploreDepth UnknownBranch =
        (fork depthLimit exploreDepth ) . PleaseRunBoth $ (runBothPaths loc exploreDepth) . Case

  -- numBytes allows us to specify how many bytes of the returned value is relevant
  -- e.g. for JUMP, usually only 2 or 3 bytes can be relevant. Avoid
  -- getting solutions that are nonsensical
  manySolutions maxDepth maxWidth ewordExpr numBytes continue = do
    pathconds <- use #constraints
    vm <- get
    case Expr.enumerateViaSmallSubterm maxWidth pathconds ewordExpr of
      Just (_, [(v, _)]) -> continue $ Just v
      Just (atoms, groups) -> forkOnSubterm maxDepth atoms groups (continue . Just)
      Nothing -> query $ PleaseGetSols ewordExpr numBytes (pathconds <> Preimages.recordedProps vm.keccakPreImgs) $ \case
          Just concVals -> do
            assign #result Nothing
            case concVals of
              -- zero solutions means that we are in a branch that's not possible
              -- so revert all frames and stop all execution on this branch
              [] -> finishAllFramesAndStop
              [val] -> do
                assign #result Nothing
                pushTo #constraints $ Expr.simplifyProp (masked .== (Lit val))
                continue $ Just val
              _ -> fork maxDepth vm.exploration.exploreDepth $ PleaseRunAll (map Lit concVals) runAllPaths
          Nothing -> do
            assign #result Nothing
            continue Nothing
    where
      -- the solutions are only for the low numBytes bytes, so pin only those
      masked = if numBytes >= 32 then ewordExpr
               else Expr.and (Lit (2 ^ (8 * numBytes) - 1)) ewordExpr
      runAllPaths val = do
        assign #result Nothing
        pushTo #constraints $ Expr.simplifyProp (masked .== val)
        case val of
          Lit v -> continue $ Just v
          _ -> internalError "runAllPaths can only get concrete values here"

concreteFrameMemory :: EVM Concrete MutableMemory
concreteFrameMemory = gets $ \vm -> case vm.state.memory of
  ConcreteMemory mem -> mem

-- | Sender fees and receipts share a charge. Block execution capacity
-- instead counts pre-refund work, independently of state creation.
gasSettlement :: VM Concrete -> StateGas.Settlement
gasSettlement vm =
  let tx = vm.tx
      refunds = sum (snd <$> tx.subState.refunds)
  in StateGas.settle tx.gaslimit tx.txdataFloorGas refunds vm.state.gas vm.state.reservoir

instance VMOps Concrete where
  accessStackMemory offset size = accessLiteralMemoryRange offset (into size)

  loadMemoryWord offset = do
    mem <- concreteFrameMemory
    lift $ readConcreteMemoryWord mem offset

  storeMemoryWord offset value = do
    mem <- concreteFrameMemory
    writeConcreteMemoryWord mem offset value

  storeMemoryByte offset value = do
    mem <- concreteFrameMemory
    -- accessStackMemory has already bounded the full offset.
    let off = fromIntegral (lowLimb offset)
    buf <- expandMemory mem (off + 1)
    lift $ VS.Mutable.write buf off (fromIntegral (lowLimb value))
    where
      lowLimb (W256 (Word256 _ (Word128 _ low))) = low

  setMemoryExpression buf = forceConcreteBuf (Expr.simplify buf) "symbolic buffer in concrete memory" $ \bytes -> do
    mem <- lift $ VS.thaw (byteStringToVector bytes)
    assign (#state % #memory) (ConcreteMemory mem)

  burn' n continue = forwardGas n $ do
    #burned %= (+ n)
    continue

  capCallGas available requested = min requested (allButOne64th available)

  forwardGas n continue = do
    available <- use (#state % #gas)
    if n <= available
      then do
        #state % #gas %= subtract n
        continue
      else
        vmError (OutOfGas available n)

  reclaimGas amount = modifying' (#state % #gas) (+ amount)

  burnExp exponent continue = do
    FeeSchedule {..} <- gets (.block.schedule)
    let cost = if exponent == 0
          then g_exp
          else g_exp + g_expbyte * unsafeInto (ceilDiv (1 + log2 exponent) 8)
    burn cost continue

  burnSha3 (forceLit -> xSize) continue = do
    FeeSchedule {..} <- gets (.block.schedule)
    burn (g_sha3 + g_sha3word * ceilDiv (unsafeInto xSize) 32) continue

  burnCalldatacopy (forceLit -> xSize) continue = do
    FeeSchedule {..} <- gets (.block.schedule)
    burn (g_verylow + g_copy * ceilDiv (unsafeInto xSize) 32) continue

  burnCodecopy (forceLit -> n) continue =
    case tryFrom n of
      Left _ -> vmError IllegalOverflow
      Right n' -> do
        FeeSchedule {..} <- gets (.block.schedule)
        if n' <= ( (maxBound :: Word64) - g_verylow ) `div` g_copy * 32 then
          burn (g_verylow + g_copy * ceilDiv (unsafeInto n) 32) continue
        else vmError IllegalOverflow

  burnExtcodecopy extAccount (forceLit -> codeSize) continue = do
    FeeSchedule {..} <- gets (.block.schedule)
    accessAndBurn extAccount (g_extcode + g_copy * ceilDiv (unsafeInto codeSize) 32) continue

  burnReturndatacopy (forceLit -> xSize) continue = do
    FeeSchedule {..} <- gets (.block.schedule)
    burn (g_verylow + g_copy * ceilDiv (unsafeInto xSize) 32) continue

  burnLog (forceLit -> xSize) n continue = do
    case tryFrom xSize of
      Right sz -> do
        FeeSchedule {..} <- gets (.block.schedule)
        burn (g_log + g_logdata * sz + (into n) * g_logtopic) continue
      _ -> vmError IllegalOverflow

  defaultSlotNumber = 0
  initialGas = 0

  ensureGas amount continue = do
    availableGas <- use (#state % #gas)

    if availableGas <= amount then
      vmError (OutOfGas availableGas amount)
    else continue

  gasTryFrom (forceLit -> w256) =
    -- EVM spec: gas values larger than Word64 max should be treated as "max gas"
    -- The 63/64 rule will cap it appropriately later
    -- Note: We can't use tryFrom here because TryFrom W256 Word64 always succeeds (truncates)
    if w256 > into (maxBound :: Word64)
    then Right maxBound  -- Cap at Word64 max for overflow
    else Right (unsafeInto w256)

  grantCall FeeSchedule{..} mayCreate (forceLit -> value) requested continue = do
    let accountCharge = if mayCreate && value /= 0 then StateGas.newAccountCost else 0
        stipend = if value == 0 then 0 else g_callstipend
    -- Any state spill thins the 63/64 cap. Never use the stipend to
    -- afford a new account.
    chargeStateGas accountCharge $ do
      available <- use (#state % #gas)
      let grant = capCallGas available requested + stipend
      creditGas stipend
      continue accountCharge grant

  creditGas amount = do
    modifying #burned (subtract amount)
    reclaimGas amount

  payRefunds = do
    -- compute and pay the refund to the caller and the
    -- corresponding payment to the miner
    block        <- use #block
    tx           <- use #tx
    settlement   <- gets gasSettlement

    let
      gasUsed      = settlement.userGas
      originPay    = into (tx.gaslimit - gasUsed) * tx.gasprice
      minerPay     = tx.priorityFee * (into gasUsed)

    modifying (#env % #contracts)
       (Map.adjust (over #balance (Expr.add (Lit originPay))) tx.origin)
    -- Only create the fee recipient at settlement. A placeholder
    -- during preparation would make a missing authority look present.
    when (minerPay /= 0) $ modifying (#env % #contracts) $
      Map.alter (Just . over #balance (Expr.add (Lit minerPay)) . fromMaybe emptyContract) block.coinbase

  pushGas = do
    vm <- get
    push (into vm.state.gas)

  enoughGas cost gasCap = cost <= gasCap
  subGas gasCap cost = gasCap - cost
  toGas = id
  gasWord = Just
  whenSymbolicElse _ a = a
  partial _ = internalError "won't happen during concrete exec"
  branch _ (forceLit -> cond) continue = continue (cond > 0)
  manySolutions _ _ _ = internalError "SMT solver should never be needed in concrete mode"

-- Create symbolic VM from concrete VM
symbolify :: VM Concrete -> VM Symbolic
symbolify vm =
  vm { result = symbolifyResult <$> vm.result
     , state  = symbolifyFrameState vm.state
     , frames = symbolifyFrame <$> vm.frames
     , burned = ()
     }

symbolifyFrameState :: FrameState Concrete -> FrameState Symbolic
symbolifyFrameState state = case state.memory of
  ConcreteMemory bytes -> state { gas = (), stack = map Lit state.stack, memory = ConcreteMemory bytes }

symbolifyFrame :: Frame Concrete -> Frame Symbolic
symbolifyFrame frame = frame { state = symbolifyFrameState frame.state }

symbolifyResult :: VMResult Concrete -> VMResult Symbolic
symbolifyResult result =
  case result of
    HandleEffect _ -> internalError "shouldn't happen"
    VMFailure e -> VMFailure e
    VMSuccess b -> VMSuccess b


burn :: VMOps t => Word64 -> EVM t () -> EVM t ()
burn = burn' . toGas

-- | Roll back state costs before forfeiting the entire execution remainder,
-- including any spill just repaid. An intercepted halt must not return it.
burnRemainingGas :: VMOps t => EVM t ()
burnRemainingGas = do
  updateReservoir StateGas.restore
  remaining <- use (#state % #gas)
  burn' remaining (pure ())

-- | State costs may spill into execution gas. Like burn, do not run
-- the continuation on failure, or concretize symbolic gas.
chargeStateGas :: VMOps t => Word64 -> EVM t () -> EVM t ()
chargeStateGas amount continue = do
  state <- use #state
  case gasWord state.gas of
    Nothing -> continue
    Just gas -> case StateGas.charge amount gas state.reservoir of
      Nothing -> vmError (OutOfGas (gas + state.reservoir.left) amount)
      Just (remaining, meter) -> burn (gas - remaining) $ do
        assign (#state % #reservoir) meter
        continue

refundStateGas :: VMOps t => Word64 -> EVM t ()
refundStateGas amount = updateReservoir (StateGas.credit amount)

-- | Return execution gas repaid from a state charge.
updateReservoir :: VMOps t => (StateGas.Meter -> (Word64, StateGas.Meter)) -> EVM t ()
updateReservoir f = do
  meter <- use (#state % #reservoir)
  let (paid, updated) = f meter
  assign (#state % #reservoir) updated
  creditGas paid

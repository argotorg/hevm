{-# LANGUAGE GADTs #-}

-- | Predecode the stack effect of short stretches of concrete runtime code.
-- The input stack stays persistent across hevm frames. Only the slots that a
-- block reads and its arithmetic intermediates need indexed scratch storage.
module EVM.Concrete.Blocks.Plan
  ( Entry(..), StackBlock(..), Program(..), entryAt, ProgramCache, newProgramCache, prepareProgram
  , FrameField(..), Source(..), Action(..), scratchInputs, maxBlockLength
  ) where

import Control.Monad.ST (runST)
import Data.ByteString qualified as BS
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import qualified Data.List as List
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV
import Data.Vector.Unboxed qualified as U
import Data.Vector.Unboxed.Mutable qualified as UM
import Data.Word (Word8, Word64)
import Witch (into)

import EVM.Expr qualified as Expr
import EVM.Concrete qualified as Concrete
import EVM.Op (getOp)
import EVM.Types (ContractCode(..), GenericOp(..), RuntimeCode(..), W256, internalError)

data Source = Input !Int | Constant !W256 | Temporary !Int

data Action
  = ApplyOne (W256 -> W256) !Source
  | ApplyTwo (W256 -> W256 -> W256) !Source !Source

data Fee = Base | VeryLow | Low | Destination deriving Eq
data Instruction
  = Push !W256 | Duplicate !Int | Exchange !Int | Pop | DestinationMarker
  | Unary (W256 -> W256) | Binary (W256 -> W256 -> W256)

data StackBlock = StackBlock
  { endPC        :: !Int
  , required     :: !Int
  , tailDrop     :: !Int -- entry cells preceding the shared output tail
  , peakGrowth   :: !Int
  , heightChange :: !Int
  , pcs          :: !(U.Vector Int)
  , baseCount    :: !Word64
  , veryLowCount :: !Word64
  , lowCount     :: !Word64
  , destCount    :: !Word64
  , actions      :: ![Action]
  , outputs      :: ![Source] -- deepest first, for rebuilding a shared list tail
  }

data FrameField = Caller | CallValue | CallDataSize | ReturnDataSize | RemainingGas
data Entry = Standard | StackRun !StackBlock | Jump | JumpIf | HashMemory | LoadWord | StoreWord | StoreByte | LoadStorage
           | LoadCallData | ReadField !FrameField
data Program = Program !BS.ByteString !(V.Vector Entry) !(U.Vector Word8)

-- Only stack blocks need a boxed descriptor. Their tag is ADD (0x01),
-- which the planner always collects. Other instruction starts retain their
-- opcode. Interior bytes have the default tag, STOP (0x00).
-- The caller bounds-checks the PC before indexing either vector.
entryAt :: Program -> Int -> Entry
entryAt (Program _ descriptors tags) pc = case U.unsafeIndex tags pc of
  1 -> V.unsafeIndex descriptors pc
  0x20 -> HashMemory
  0x33 -> ReadField Caller
  0x34 -> ReadField CallValue
  0x35 -> LoadCallData
  0x36 -> ReadField CallDataSize
  0x3d -> ReadField ReturnDataSize
  0x51 -> LoadWord
  0x52 -> StoreWord
  0x53 -> StoreByte
  0x54 -> LoadStorage
  0x56 -> Jump
  0x57 -> JumpIf
  0x5a -> ReadField RemainingGas
  _ -> Standard
{-# INLINE entryAt #-}

-- | A bounded, shareable cache of analysed runtime bytecode.
newtype ProgramCache = ProgramCache (IORef [(BS.ByteString, Program)])

newProgramCache :: IO ProgramCache
newProgramCache = ProgramCache <$> newIORef []

maxBlockLength, scratchInputs :: Int
maxBlockLength = 64
-- Each preceding instruction can remove at most one net slot. SWAP16
-- needs seventeen live operands at the final instruction.
scratchInputs = maxBlockLength - 1 + 17

-- | Look up or analyse concrete runtime code. Init code and symbolic code use exec1.
prepareProgram :: ProgramCache -> ContractCode -> IO (Maybe Program)
prepareProgram (ProgramCache cache) (RuntimeCode (ConcreteRuntimeCode bytes)) = do
  recentlyUsed <- readIORef cache
  case lookup bytes recentlyUsed of
    Just program -> pure (Just program)
    Nothing -> do
      -- Publish a single shared thunk. Concurrent workers can use the same
      -- analysis without holding the IORef while it scans the bytecode.
      program <- atomicModifyIORef' cache $ \entries ->
        case lookup bytes entries of
          Just shared -> (entries, shared)
          Nothing ->
            let shared = analyse bytes
            in ((bytes, shared) : take 15 entries, shared)
      pure (Just program)
prepareProgram _ _ = pure Nothing

decode :: BS.ByteString -> Int -> Maybe (Fee, Instruction, Int)
decode bytes pc = case getOp (BS.index bytes pc) of
  OpPush0 -> base (Push 0)
  OpPush width ->
    let size = into width
        value = Concrete.pushImmediate bytes (pc + 1) size
    in Just (VeryLow, Push value, pc + 1 + size)
  OpDup depth -> cheap (Duplicate (into depth - 1))
  OpSwap depth -> cheap (Exchange (into depth))
  OpPop -> base Pop
  OpJumpdest -> Just (Destination, DestinationMarker, pc + 1)
  OpAdd -> binary Expr.add
  OpMul -> lowBinary Expr.mul
  OpSub -> binary Expr.sub
  OpDiv -> lowBinary Expr.div
  OpMod -> lowBinary Expr.mod
  OpLt -> binary Expr.lt
  OpGt -> binary Expr.gt
  OpSlt -> binary Expr.slt
  OpSgt -> binary Expr.sgt
  OpEq -> binary Expr.eq
  OpIszero -> cheap (Unary Expr.iszero)
  OpAnd -> binary Expr.and
  OpOr -> binary Expr.or
  OpXor -> binary Expr.xor
  OpNot -> cheap (Unary Expr.not)
  OpShl -> binary Expr.shl
  OpShr -> binary Expr.shr
  _ -> Nothing
  where
    base op = Just (Base, op, pc + 1)
    cheap op = Just (VeryLow, op, pc + 1)
    binary = cheap . Binary
    lowBinary f = Just (Low, Binary f, pc + 1)

data Analysis = Analysis
  { stack       :: [Source]
  , reverseOps  :: [Action]
  , temps       :: !Int
  , change      :: !Int
  , need        :: !Int
  , peak        :: !Int
  , baseFees    :: !Word64
  , veryLowFees :: !Word64
  , lowFees     :: !Word64
  , destFees    :: !Word64
  }

-- Start with symbolic slot numbers. Taking a prefix at the end reveals just
-- the outputs that differ from the untouched tail of the entry stack.
initial :: Analysis
initial = Analysis (map Input [0..]) [] 0 0 0 0 0 0 0 0

apply :: Analysis -> (Fee, Instruction) -> Analysis
apply state (fee, ins) =
  let (arity, adjustment, slots, op) = transform ins state.stack
      change = state.change + adjustment
      next = state
        { stack = slots, change = change, need = max state.need (arity - state.change)
        , peak = max state.peak change
        , baseFees = if fee == Base then state.baseFees + 1 else state.baseFees
        , veryLowFees = if fee == VeryLow then state.veryLowFees + 1 else state.veryLowFees
        , lowFees = if fee == Low then state.lowFees + 1 else state.lowFees
        , destFees = if fee == Destination then state.destFees + 1 else state.destFees
        }
  in case op of
    Nothing -> next
    Just action -> next { reverseOps = action : state.reverseOps, temps = state.temps + 1 }
  where
    transform (Push value) xs = (0, 1, Constant value : xs, Nothing)
    transform (Duplicate n) xs = (n+1, 1, (xs !! n) : xs, Nothing)
    transform (Exchange n) (top:xs) = case splitAt (n-1) xs of
      (prefix, old:rest) -> (n+1, 0, old : (prefix ++ (top : rest)), Nothing)
      _ -> internalError "finite stack during bytecode analysis"
    transform Pop (_:xs) = (1, -1, xs, Nothing)
    transform DestinationMarker xs = (0, 0, xs, Nothing)
    transform (Unary f) (Constant x:xs) = (1, 0, Constant (f x) : xs, Nothing)
    transform (Unary f) (x:xs) = (1, 0, Temporary state.temps : xs, Just (ApplyOne f x))
    transform (Binary f) (Constant x:Constant y:xs) =
      (2, -1, Constant (f x y) : xs, Nothing)
    transform (Binary f) (x:y:xs) = (2, -1, Temporary state.temps : xs, Just (ApplyTwo f x y))
    transform _ _ = internalError "finite stack during bytecode analysis"

analyse :: BS.ByteString -> Program
analyse bytes = runST $ do
  table <- MV.replicate (BS.length bytes) Standard
  tags <- UM.replicate (BS.length bytes) 0
  let scan !pc
        | pc >= BS.length bytes = pure ()
        | otherwise = case collect pc 0 [] [] of
            (end, [], _) -> do
              UM.write tags pc (BS.index bytes pc)
              scan end
            (end, operations, positions) -> do
              let a = List.foldl' apply initial (reverse operations)
                  exposed = a.need + a.change
                  -- Outputs are deepest first. The original list already holds
                  -- the deepest unchanged input cells in the required order.
                  share cut (Input i:rest) | i == cut - 1 = share (cut - 1) rest
                  share cut rest = (cut, rest)
                  (tailDrop, outputs) = share a.need (reverse (take exposed a.stack))
                  block = StackBlock end a.need tailDrop a.peak a.change (U.fromList (reverse positions))
                            a.baseFees a.veryLowFees a.lowFees a.destFees (reverse a.reverseOps)
                            outputs
              MV.write table pc (StackRun block)
              UM.write tags pc 1
              scan end
      collect pc count ops positions
        | pc >= BS.length bytes || count == maxBlockLength = (pc, ops, positions)
        -- A valid jump may enter at this instruction.
        | count > 0 && BS.index bytes pc == 0x5b = (pc, ops, positions)
        | otherwise = case decode bytes pc of
            Just (fee,op,next) -> collect next (count+1) ((fee,op):ops) (pc:positions)
            Nothing -> (if count == 0 then pc+1 else pc, ops, positions)
  scan 0
  Program bytes <$> V.unsafeFreeze table <*> U.unsafeFreeze tags

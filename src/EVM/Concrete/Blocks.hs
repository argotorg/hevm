{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Batched execution for concrete runtime bytecode. Clients observe the
-- original instruction offsets while the evaluator keeps stack, gas and PC
-- local across instructions. Unsupported or exceptional steps return to
-- the caller at the precise VM state where normal @exec1@ can resume.
module EVM.Concrete.Blocks
  ( Program, ProgramCache, newProgramCache, prepareProgram
  , Scratch, newScratch, runConcreteBlocks
  ) where

import Data.Bits ((.&.), complement)
import Data.ByteString qualified as BS
import Data.ByteString.Unsafe qualified as BSUnsafe
import Data.DoubleWord (Word128(..), Word256(..))
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing)
import Data.Set qualified as Set
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV
import Data.Vector.Storable qualified as SV
import Data.Vector.Storable.ByteString (vectorToByteString)
import Data.Vector.Storable.Mutable qualified as SM
import Data.Vector.Unboxed qualified as U
import Data.Word (Word8, Word64)
import Foreign.Ptr (castPtr, plusPtr)
#if __GLASGOW_HASKELL__ >= 912
import GHC.Exts (Int(I#), readWord8OffAddrAsWord64#, writeWord8OffAddrAsWord64#)
import GHC.IO (IO(..))
import GHC.Ptr (Ptr(..))
import GHC.Word (Word64(W64#))
#else
import Foreign.Marshal.Alloc (allocaBytesAligned)
import Foreign.Marshal.Utils (copyBytes)
import Foreign.Ptr (Ptr, ptrToIntPtr)
import Foreign.Storable (peekByteOff, pokeByteOff)
#endif
import Witch (into, unsafeInto)

import EVM (accessConcreteStorage, currentContract, isOpStart, isPrecompileAddr', memoryCost)
import EVM.Concrete.Blocks.Plan
import EVM.Expr qualified as Expr
import EVM.FeeSchedule (FeeSchedule(..))
import EVM.HashCons (hashConsExpr)
import EVM.Types (ContractCode(..), EType(EWord), Expr(..), FrameState(..), RuntimeCode(..), VM(..), VMType(Concrete))
import EVM.Types qualified as EVM

-- | Scratch space for one executing thread. Allocate it independently per worker.
newtype Scratch = Scratch (MV.IOVector (Expr EWord))

newScratch :: IO Scratch
newScratch = Scratch <$> MV.new (scratchInputs + maxBlockLength)

-- The suffix that the block never reads remains a persistent list. Temporary
-- addresses are relative to a disjoint area of the same transaction-local vector.
-- The planner admits at most maxBlockLength instructions. Each pops at most
-- one net word, and SWAP16 reads at most seventeen inputs. All input indices
-- therefore fit in scratchInputs. Each instruction defines at most one
-- temporary in the remaining maxBlockLength slots.
applyBlock :: Scratch -> StackBlock -> [Expr EWord] -> IO [Expr EWord]
applyBlock (Scratch scratch) block stack = do
  tailStack <- loadInputs block.tailDrop 0 stack
  _ <- loadInputs block.required block.tailDrop tailStack
  runActions 0 block.actions
  buildOutput block.outputs tailStack
  where
    loadInputs end !i xs | i == end = pure xs
    loadInputs end i (x:xs) = MV.unsafeWrite scratch i x >> loadInputs end (i+1) xs
    loadInputs _ _ [] = EVM.internalError "validated stack is shorter than the block inputs"

    readSource (Input i) = MV.unsafeRead scratch i
    readSource (Temporary i) = MV.unsafeRead scratch (scratchInputs + i)
    readSource (Constant word) = pure word

    runActions _ [] = pure ()
    runActions !i (op:ops) = do
      value <- case op of
        ApplyOne f a -> hashConsExpr . f <$> readSource a
        ApplyTwo f a b -> do
          x <- readSource a
          y <- readSource b
          pure (hashConsExpr (f x y))
      MV.unsafeWrite scratch (scratchInputs + i) value
      runActions (i+1) ops

    buildOutput [] xs = pure xs
    buildOutput (source:rest) xs = do
      x <- readSource source
      buildOutput rest (x:xs)

-- | Run only complete, affordable stack transitions. The original interpreter
-- handles the next instruction at its exact PC, including out-of-gas,
-- underflow/overflow, invalid jumps, precompiles and nonconcrete code.
-- Both callbacks run in execution order. The vector callback receives the
-- PCs of one affordable block and is equivalent to visiting each PC in it.
-- On return, execute one normal VM step to make progress if the PC is
-- unsupported or a guard failed.
runConcreteBlocks
  :: Scratch -> Maybe Program -> (Int -> a -> IO a) -> (U.Vector Int -> a -> IO a)
  -> VM Concrete -> a -> IO (VM Concrete, a)
runConcreteBlocks scratch (Just program@(Program bytes entries _)) visit visitBlock vm initialContext
  | Nothing <- vm.result
  , RuntimeCode (ConcreteRuntimeCode current) <- frame.code
  , current == bytes
  , LitAddr address <- frame.contract
  , not (isPrecompileAddr' address)
  , frame.pc >= 0 && frame.pc < V.length entries =
      case entryAt program frame.pc of
        Standard -> pure (vm, initialContext)
        _ -> loop False frame.pc frame.gas frame.memorySize (length frame.stack) frame.stack initialContext
  where
    frame = vm.state
    fees = vm.block.schedule
    -- Contract lookup is invariant across the instructions in this run.
    jumpMap = (\contract -> contract.opIxMap) <$> currentContract vm
    -- DELEGATECALL executes another account's code with the caller's storage.
    storageAccount = Map.lookup frame.contract vm.env.contracts

    maxWordEnd = fromMaybe maxBound (EVM.toIntOffset Expr.maxBytes)
    jumpTarget w
      | Just pc <- EVM.toIntOffset w
      , pc < BS.length bytes
      , BSUnsafe.unsafeIndex bytes pc == 0x5b
      , Just opMap <- jumpMap, isOpStart opMap pc = Just pc
      | otherwise = Nothing

    -- A custom schedule could overflow Word64 when fees are added together.
    affordableSchedule = maximum [fees.g_base, fees.g_verylow, fees.g_low, fees.g_jumpdest]
                         <= maxBound `div` unsafeInto maxBlockLength

    loop !changed !pc !gas !memorySize !height stack !context =
      let finish
            | changed = pure (finishBlockRun vm pc gas memorySize stack, context)
            | otherwise = pure (vm, context)

          jump cost target consumed rest = do
            context' <- visit pc context
            loop True target (gas-cost) memorySize (height-consumed) rest context'

          -- Stay on the fast path only while the backing vector still fits.
          -- hevm handles allocation, symbolic accesses and every fault.
          wordAccess offset action = case frame.memory of
            EVM.ConcreteMemory mem
              | isNothing frame.symMemorySize
              , Just off <- EVM.toIntOffset offset
              , off < unsafeInto EVM.memoryAccessLimit
              , off <= maxWordEnd - 32
              , off <= SM.length mem - 32
              , memorySize .&. 31 == 0
              , gas >= fees.g_verylow ->
                  let end = unsafeInto off + 32
                      size = max memorySize ((end + 31) .&. complement 31)
                      expansion = if size == memorySize then 0 else
                        memoryCost fees size - memoryCost fees memorySize
                  in if expansion <= gas - fees.g_verylow
                    then action mem off size (gas - fees.g_verylow - expansion)
                    else finish
            _ -> finish

      in if pc < 0 || pc >= V.length entries then finish else
        case entryAt program pc of
          StackRun block
            | height >= block.required
            , height + block.peakGrowth <= 1024
            , affordableSchedule
            , let cost = block.baseCount * fees.g_base + block.veryLowCount * fees.g_verylow
                         + block.lowCount * fees.g_low + block.destCount * fees.g_jumpdest
            , cost <= gas -> do
                stack' <- applyBlock scratch block stack
                context' <- visitBlock block.pcs context
                loop True block.endPC (gas-cost) memorySize (height+block.heightChange) stack' context'
          ReadField field | height < 1024 && gas >= fees.g_base ->
            let remaining = gas - fees.g_base
                pushField value = do
                  context' <- visit pc context
                  loop True (pc+1) remaining memorySize (height+1) (value:stack) context'
            in case field of
              Caller -> case frame.caller of
                LitAddr addr -> pushField (Expr.litAddr addr)
                _ -> finish
              CallValue -> pushField frame.callvalue
              CallDataSize -> pushField (Expr.bufLength frame.calldata)
              ReturnDataSize -> pushField (Expr.bufLength frame.returndata)
              RemainingGas -> pushField (Lit (into remaining))
          LoadCallData -> case (stack, frame.calldata) of
            (index@(Lit off):rest, buf@(ConcreteBuf bytes'))
              | gas >= fees.g_verylow -> do
                  -- Compare the full-width offset before narrowing it. Reading
                  -- at/past the end yields a zero word, even near 2^256.
                  value <- case EVM.toIntOffset off of
                    Just n | n < BS.length bytes' ->
                      if BS.length bytes' - n >= 32
                        then Lit <$> BSUnsafe.unsafeUseAsCString bytes'
                               (\p -> readWordAt (castPtr p `plusPtr` n))
                        else pure (hashConsExpr (Expr.readWord index buf))
                    _ -> pure (Lit 0)
                  context' <- visit pc context
                  loop True (pc+1) (gas-fees.g_verylow) memorySize height (value:rest) context'
            _ -> finish
          LoadStorage -> case stack of
            Lit slot:xs
              | gas >= fees.g_warm_storage_read
              , Set.member (frame.contract, slot) vm.tx.subState.accessedStorageKeys
              , Just account <- storageAccount
              , not account.external
              , store@(ConcreteStore _) <- account.storage -> do
                  context' <- visit pc context
                  let value = Lit (accessConcreteStorage store slot)
                  loop True (pc+1) (gas-fees.g_warm_storage_read) memorySize height (value:xs) context'
            _ -> finish
          LoadWord -> case stack of
            Lit offset:xs -> wordAccess offset $ \mem off size remaining -> do
              value <- SM.unsafeWith mem $ \p -> readWordAt (p `plusPtr` off)
              context' <- visit pc context
              loop True (pc+1) remaining size height (Lit value:xs) context'
            _ -> finish
          StoreWord -> case stack of
            Lit offset:Lit value:xs -> wordAccess offset $ \mem off size remaining -> do
              SM.unsafeWith mem $ \p -> writeWordAt (p `plusPtr` off) value
              context' <- visit pc context
              loop True (pc+1) remaining size (height-2) xs context'
            _ -> finish
          HashMemory -> case (stack, frame.memory) of
            (Lit offset:Lit size:xs, EVM.ConcreteMemory mem)
              | not vm.config.recordKeccakPreImgs
              , isNothing frame.symMemorySize
              , memorySize .&. 31 == 0
              , Just off <- EVM.toIntOffset offset
              , Just n <- EVM.toIntOffset size
              , n > 0, n < 136
              , off < unsafeInto EVM.memoryAccessLimit
              , off <= SM.length mem - n
              , unsafeInto (off + n) <= memorySize
              , let cost = fees.g_sha3 + fees.g_sha3word * unsafeInto ((n + 31) `quot` 32)
              , cost <= gas -> do
                  -- The stack can retain the digest after this frame overwrites its input.
                  bytes' <- vectorToByteString <$> SV.freeze (SM.slice off n mem)
                  context' <- visit pc context
                  loop True (pc+1) (gas-cost) memorySize (height-1) (Lit (EVM.keccak' bytes'):xs) context'
            _ -> finish
          Jump -> case stack of
            Lit w:xs | gas >= fees.g_mid, Just target <- jumpTarget w ->
              jump fees.g_mid target 1 xs
            _ -> finish
          JumpIf -> case stack of
            Lit _:Lit 0:xs | gas >= fees.g_high -> jump fees.g_high (pc+1) 2 xs
            Lit w:Lit condition:xs | condition /= 0 && gas >= fees.g_high, Just target <- jumpTarget w ->
              jump fees.g_high target 2 xs
            _ -> finish
          _ -> finish
runConcreteBlocks _ _ _ _ vm context = pure (vm, context)
{-# INLINE runConcreteBlocks #-}

-- Keep the full parent VM out of the decoded loop's closure fields.
finishBlockRun :: VM Concrete -> Int -> Word64 -> Word64 -> [Expr EWord] -> VM Concrete
finishBlockRun vm pc gas memorySize stack =
  let frame = vm.state
      next = frame { pc = pc, gas = gas, memorySize = memorySize, stack = stack }
  in vm { state = next, burned = vm.burned + (frame.gas - gas) }
{-# NOINLINE finishBlockRun #-}

#if __GLASGOW_HASKELL__ >= 912
-- EVM words may start at any byte offset in memory or calldata.
readLimb :: Ptr Word8 -> Int -> IO Word64
readLimb (Ptr address) (I# offset) = IO $ \state ->
  case readWord8OffAddrAsWord64# address offset state of
    (# next, limb #) -> (# next, EVM.hton64 (W64# limb) #)
{-# INLINE readLimb #-}

writeLimb :: Ptr Word8 -> Int -> Word64 -> IO ()
writeLimb (Ptr address) (I# offset) limb = case EVM.hton64 limb of
  W64# bigEndian -> IO $ \state ->
    (# writeWord8OffAddrAsWord64# address offset bigEndian state, () #)
{-# INLINE writeLimb #-}

readWordAt :: Ptr Word8 -> IO EVM.W256
readWordAt ptr = do
  a <- readLimb ptr 0
  b <- readLimb ptr 8
  c <- readLimb ptr 16
  d <- readLimb ptr 24
  pure (EVM.W256 (Word256 (Word128 a b) (Word128 c d)))

writeWordAt :: Ptr Word8 -> EVM.W256 -> IO ()
writeWordAt ptr (EVM.W256 (Word256 (Word128 a b) (Word128 c d))) = do
  writeLimb ptr 0 a
  writeLimb ptr 8 b
  writeLimb ptr 16 c
  writeLimb ptr 24 d
#else
-- hevm's words use four big-endian limbs. Typed loads require an aligned
-- address. The byte-copy path also handles unaligned slices on strict targets.
readWordAt :: Ptr Word8 -> IO EVM.W256
readWordAt ptr
  | ptrToIntPtr ptr .&. 7 /= 0 = allocaBytesAligned 32 8 $ \aligned -> do
      copyBytes aligned ptr 32
      readAligned aligned
  | otherwise = readAligned ptr

readAligned :: Ptr Word8 -> IO EVM.W256
readAligned ptr = do
  let limb offset = EVM.hton64 <$> peekByteOff ptr offset
  a <- limb 0
  b <- limb 8
  c <- limb 16
  d <- limb 24
  pure (EVM.W256 (Word256 (Word128 a b) (Word128 c d)))

writeWordAt :: Ptr Word8 -> EVM.W256 -> IO ()
writeWordAt ptr value
  | ptrToIntPtr ptr .&. 7 /= 0 = allocaBytesAligned 32 8 $ \aligned -> do
      writeAligned aligned value
      copyBytes ptr aligned 32
  | otherwise = writeAligned ptr value

writeAligned :: Ptr Word8 -> EVM.W256 -> IO ()
writeAligned ptr (EVM.W256 (Word256 (Word128 a b) (Word128 c d))) = do
  pokeByteOff ptr 0 (EVM.hton64 a)
  pokeByteOff ptr 8 (EVM.hton64 b)
  pokeByteOff ptr 16 (EVM.hton64 c)
  pokeByteOff ptr 24 (EVM.hton64 d)
#endif

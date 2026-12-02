{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

module EVM.Concrete.Memory (wordSlice, wordSliceAt, readWord, writeWord, writeByte, readCalldataWord) where

import Control.Monad.ST (RealWorld, ST)
import Data.Bits ((.&.))
import Data.ByteString qualified as BS
import Data.ByteString.Unsafe qualified as BSUnsafe
import Data.DoubleWord (Word128(..), Word256(..))
import Data.Vector.Storable.Mutable qualified as SM
import Data.Word (Word8)
import EVM.Types (MutableMemory, W256(..), hton64, padRight, toIntOffset, word)
import Foreign.Ptr (castPtr, plusPtr)
import GHC.Exts (Int(I#), Ptr(..), readWord8OffAddrAsWord64#, writeWord8OffAddrAsWord64#)
import GHC.IO (IO(..), ioToST)
import GHC.Word (Word64(W64#))
import Witch (unsafeInto)

-- Check the full EVM offset before narrowing it to a native index.
wordSlice :: MutableMemory -> W256 -> Maybe MutableMemory
wordSlice mem offset = toIntOffset offset >>= wordSliceAt mem

wordSliceAt :: MutableMemory -> Int -> Maybe MutableMemory
wordSliceAt mem off
  | off >= 0 && off <= SM.length mem - 32 = Just (SM.unsafeSlice off 32 mem)
  | otherwise = Nothing

-- Both operations take a complete word slice. EVM memory is byte-addressed,
-- so even a full word can start at an unaligned address.
readWord :: MutableMemory -> ST RealWorld W256
readWord bytes = ioToST $ SM.unsafeWith bytes readWordAt

readWordAt :: Ptr Word8 -> IO W256
readWordAt ptr = do
  a <- readLimb ptr 0
  b <- readLimb ptr 8
  c <- readLimb ptr 16
  d <- readLimb ptr 24
  pure (W256 (Word256 (Word128 a b) (Word128 c d)))

-- A read at or beyond the end of calldata returns zero even near 2^256.
readCalldataWord :: BS.ByteString -> W256 -> ST RealWorld W256
readCalldataWord bytes offset
  | Just off <- toIntOffset offset, off < BS.length bytes =
      if BS.length bytes - off >= 32
        then ioToST $ BSUnsafe.unsafeUseAsCString bytes $ \ptr ->
          readWordAt (castPtr ptr `plusPtr` off)
        else pure (word (padRight 32 (BS.drop off bytes)))
  | otherwise = pure 0

writeWord :: MutableMemory -> W256 -> ST RealWorld ()
writeWord bytes (W256 (Word256 (Word128 a b) (Word128 c d))) =
  ioToST $ SM.unsafeWith bytes $ \ptr -> do
    writeLimb ptr 0 a
    writeLimb ptr 8 b
    writeLimb ptr 16 c
    writeLimb ptr 24 d

-- MSTORE8 truncates the stack word to its least significant byte.
writeByte :: MutableMemory -> Int -> W256 -> ST RealWorld ()
writeByte mem off (W256 (Word256 _ (Word128 _ low))) =
  SM.write mem off (unsafeInto (low .&. 0xff))

readLimb :: Ptr Word8 -> Int -> IO Word64
readLimb (Ptr addr) (I# offset) = IO $ \s ->
  case readWord8OffAddrAsWord64# addr offset s of
    (# s', w #) -> (# s', hton64 (W64# w) #)

writeLimb :: Ptr Word8 -> Int -> Word64 -> IO ()
writeLimb (Ptr addr) (I# offset) w = case hton64 w of
  W64# be -> IO $ \s -> (# writeWord8OffAddrAsWord64# addr offset be s, () #)

module EVM.Keccak.Digest (singleBlockWord) where

import Data.ByteString (ByteString)
import Data.ByteString.Unsafe qualified as BSUnsafe
import Data.DoubleWord (Word128(..), Word256(..))
import Data.Word (Word8, byteSwap64)
import Foreign.C.Types (CInt(..), CSize(..))
import Foreign.Marshal.Alloc (allocaBytesAligned)
import Foreign.Ptr (Ptr, castPtr)
import Foreign.Storable (peekByteOff)
import System.IO.Unsafe (unsafeDupablePerformIO)

-- The linked precompile hashes one Keccak-256 rate block synchronously.
-- Its lanes use host byte order. The output buffer belongs to this call.
foreign import ccall unsafe "sha3_256"
  hashKeccak256 :: Ptr Word8 -> CSize -> Ptr Word8 -> CSize -> IO CInt

singleBlockWord :: ByteString -> Maybe Word256
singleBlockWord bs = unsafeDupablePerformIO $
  BSUnsafe.unsafeUseAsCStringLen bs $ \(input, n) ->
    allocaBytesAligned 32 8 $ \out -> do
      rc <- hashKeccak256 out 32 (castPtr input) (fromIntegral n)
      if rc /= 0 then pure Nothing else do
        let limb i = byteSwap64 <$> peekByteOff out i
        a <- limb 0
        b <- limb 8
        c <- limb 16
        d <- limb 24
        pure (Just $! Word256 (Word128 a b) (Word128 c d))

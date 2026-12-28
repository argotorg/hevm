module EVM.Precompiled (execute) where

import Control.Exception (mask_)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS

import Foreign.C
import Foreign.Ptr
import Foreign.ForeignPtr

import System.IO.Unsafe

-- | Opaque representation of the C library's context struct.
data EthjetContext

foreign import ccall unsafe "ethjet_init"
  ethjet_init :: IO (Ptr EthjetContext)
foreign import ccall unsafe "&ethjet_free"
  ethjet_free :: FunPtr (Ptr EthjetContext -> IO ())

type Ethjet = Ptr EthjetContext -> CInt -> Ptr CChar -> CSize -> Ptr CChar -> CSize -> IO CInt

-- BLS calls may be long-running. Preserve the existing FFI convention
-- for the legacy adapters (in particular libff's global initialization).
foreign import ccall unsafe "ethjet" ethjet :: Ethjet
foreign import ccall safe "ethjet" ethjetBls :: Ethjet

-- Lazy evaluation ensures this context is only initialized once,
-- and `unsafePerformIO` in such situations is a common pattern.
--
-- We use a "foreign pointer" annotated with a finalizer.
globalContext :: ForeignPtr EthjetContext
{-# NOINLINE globalContext #-}
globalContext =
  unsafePerformIO $ mask_ $ do
    ctx <- ethjet_init
    if ctx == nullPtr then fail "ethjet initialization failed"
    else newForeignPtr ethjet_free ctx

data KZGSettings

foreign import ccall safe "ethjet_kzg_init"
  ethjet_kzg_init :: IO (Ptr KZGSettings)
foreign import ccall unsafe "&ethjet_kzg_free"
  ethjet_kzg_free :: FinalizerPtr KZGSettings
foreign import ccall safe "ethjet_point_evaluation"
  ethjet_point_evaluation
    :: Ptr KZGSettings -> Ptr CChar -> CSize -> Ptr CChar -> CSize -> IO CInt

-- Publish only fully initialized, immutable settings. Do not pay the
-- setup cost for unrelated precompiles or treat setup failure as bad calldata.
{-# NOINLINE kzgSettings #-}
kzgSettings :: ForeignPtr KZGSettings
kzgSettings = unsafePerformIO $ mask_ $ do
  settings <- ethjet_kzg_init
  if settings == nullPtr then fail "KZG trusted setup initialization failed"
  else newForeignPtr ethjet_kzg_free settings

-- | Run a given precompiled contract using the C library.
execute
  :: Int                -- ^ The number of the precompiled contract
  -> ByteString         -- ^ The input buffer
  -> Int                -- ^ The desired output size
  -> Maybe ByteString   -- ^ Hopefully, the output buffer
execute _ _ outputSize | outputSize < 0 = Nothing
execute contract input outputSize = unsafePerformIO $
  BS.useAsCStringLen input $ \(inputPtr, inputSize) -> do
    outputForeignPtr <- mallocForeignPtrBytes outputSize
    withForeignPtr outputForeignPtr $ \outputPtr -> do
      let invoke f = f inputPtr (fromIntegral inputSize) outputPtr (fromIntegral outputSize)
          run f = withForeignPtr globalContext $ \ctx -> invoke (f ctx (fromIntegral contract))
      status <- case contract of
        0x0a -> withForeignPtr kzgSettings $ \settings -> invoke (ethjet_point_evaluation settings)
        _ | contract >= 0x0b && contract <= 0x11 -> run ethjetBls
        _ -> run ethjet
      case status of
        1 -> Just <$> BS.packCStringLen (outputPtr, outputSize)
        0 -> pure Nothing
        _ -> fail $ "Native precompile failed internally: " <> show contract

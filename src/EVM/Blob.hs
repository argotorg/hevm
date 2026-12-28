module EVM.Blob
  ( BlobSchedule(..)
  , amsterdamBlobSchedule
  , gasPerBlob, maxBlobsPerTx
  , blobBaseFee, calcExcessBlobGas
  ) where

import Data.Word (Word64)
import EVM.Types (W256)

-- | EIP-7840. Target and maximum count blobs, not blob gas.
data BlobSchedule = BlobSchedule
  { target :: Word64
  , maxBlobs :: Word64
  , baseFeeUpdateFraction :: Word64
  } deriving (Eq, Show)

amsterdamBlobSchedule :: BlobSchedule
amsterdamBlobSchedule = BlobSchedule 14 21 11684671

gasPerBlob :: Word64
gasPerBlob = 131072

-- | EIP-7594 limits each transaction independently of the block schedule.
maxBlobsPerTx :: Int
maxBlobsPerTx = 6

validateSchedule :: BlobSchedule -> Either String ()
validateSchedule s
  | s.baseFeeUpdateFraction == 0 = Left "Zero blob base fee update fraction"
  | s.maxBlobs == 0 || s.target > s.maxBlobs = Left "Invalid blob target or maximum"
  | s.maxBlobs > maxBound `div` gasPerBlob = Left "Block blob gas limit exceeds uint64"
  | otherwise = Right ()

-- | EIP-4844 fake_exponential with minimum fee 1. Terms are non-negative,
-- so stop as soon as the result cannot fit in a stack word. This bounds
-- both the work and the size of intermediates even for hostile headers.
blobBaseFee :: BlobSchedule -> Word64 -> Either String W256
blobBaseFee s excess = validateSchedule s >> go 1 denominator 0
  where
    denominator = toInteger s.baseFeeUpdateFraction
    limit = (toInteger (maxBound :: W256) + 1) * denominator
    go !i !term !acc
      | acc >= limit = Left "Blob base fee exceeds uint256"
      | term == 0 = Right (fromInteger (acc `div` denominator))
      | otherwise = go (i + 1) (term * toInteger excess `div` (denominator * i)) (acc + term)

-- | EIP-7918. Use the child's schedule even for the parent price at a
-- transition. The reserve changes excess accumulation, not the price itself.
calcExcessBlobGas :: BlobSchedule -> Word64 -> Word64 -> W256 -> Either String Word64
calcExcessBlobGas s parentExcess parentUsed parentBaseFee = do
  validateSchedule s
  if parentUsed > maxBound - parentExcess then Left "Parent blob gas exceeds uint64"
  else if total < targetGas then Right 0
  else do
    price <- blobBaseFee s parentExcess
    pure $ if 8192 * toInteger parentBaseFee > toInteger gasPerBlob * toInteger price
      then parentExcess + fromInteger (toInteger parentUsed * toInteger (s.maxBlobs - s.target) `div` toInteger s.maxBlobs)
      else total - targetGas
  where
    total = parentExcess + parentUsed
    targetGas = gasPerBlob * s.target

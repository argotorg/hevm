module EVM.Block.Header
  ( Header(..), HeaderExtension(..), HeaderError(..)
  , decodeHeader, encodeHeader, headerHash
  , validateHeader, validateParent, validateDeclaredBlobGas, validateBlockSize
  ) where

import Control.Monad (unless, when)
import Data.Bifunctor (first)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Word (Word64)

import EVM.Blob (BlobSchedule(..), calcExcessBlobGas, gasPerBlob)
import EVM.RLP (RLP(..), octetsFull, rlpencode, rlpWord256)
import EVM.Types (Addr, W256, asBE, fromBE, keccak', word, word160Bytes, word256Bytes)

data Header = Header
  { parentHash :: W256
  , uncleHash :: W256
  , coinbase :: Addr
  , stateRoot :: W256
  , transactionsTrie :: W256
  , receiptTrie :: W256
  , bloom :: ByteString
  , difficulty :: W256
  , number :: Word64
  , gasLimit :: Word64
  , gasUsed :: Word64
  , timestamp :: Word64
  , extraData :: ByteString
  , mixHash :: W256
  , nonce :: Word64
  , baseFeePerGas :: W256
  , withdrawalsRoot :: W256
  , blobGasUsed :: Word64
  , excessBlobGas :: Word64
  , parentBeaconBlockRoot :: W256
  , requestsHash :: W256
  , extension :: Maybe HeaderExtension
  } deriving (Eq, Show)

-- | Mandatory for every executed block. An initial parent supplied
-- solely for its hash and gas parameters can predate these fields.
data HeaderExtension = HeaderExtension
  { blockAccessListHash :: W256
  , slotNumber :: Word64
  } deriving (Eq, Show)

-- | Decode the wire format, not the validity rules for a particular child.
-- In particular a genesis header need not itself be a valid successor.
decodeHeader :: RLP -> Either String Header
decodeHeader (List
    (parentHash : uncleHash : coinbase : stateRoot : transactionsTrie : receiptTrie :
     bloom : difficulty : number : gasLimit : gasUsed : timestamp : extraData :
     mixHash : nonce : baseFeePerGas : withdrawalsRoot : blobGasUsed :
     excessBlobGas : parentBeaconBlockRoot : requestsHash : rest)) =
  Header <$> hash "parentHash" parentHash
         <*> hash "uncleHash" uncleHash
         <*> (fromBE <$> fixed "coinbase" 20 coinbase)
         <*> hash "stateRoot" stateRoot
         <*> hash "transactionsTrie" transactionsTrie
         <*> hash "receiptTrie" receiptTrie
         <*> fixed "bloom" 256 bloom
         <*> uint "difficulty" 32 difficulty
         <*> uint "number" 8 number
         <*> uint "gasLimit" 8 gasLimit
         <*> uint "gasUsed" 8 gasUsed
         <*> uint "timestamp" 8 timestamp
         <*> bytes "extraData" extraData
         <*> hash "mixHash" mixHash
         <*> (fromBE <$> fixed "nonce" 8 nonce)
         <*> uint "baseFeePerGas" 32 baseFeePerGas
         <*> hash "withdrawalsRoot" withdrawalsRoot
         <*> uint "blobGasUsed" 8 blobGasUsed
         <*> uint "excessBlobGas" 8 excessBlobGas
         <*> hash "parentBeaconBlockRoot" parentBeaconBlockRoot
         <*> hash "requestsHash" requestsHash
         <*> extension rest
  where
    bytes _ (BS b) = Right b
    bytes name _ = Left $ name <> " must be an RLP string"
    fixed name size item = do
      b <- bytes name item
      unless (BS.length b == size) $ Left $ name <> " must be " <> show size <> " bytes"
      pure b
    hash name item = word <$> fixed name 32 item
    uint :: Integral a => String -> Int -> RLP -> Either String a
    uint name size item = do
      b <- bytes name item
      when (BS.length b > size) $ Left $ name <> " exceeds " <> show size <> " bytes"
      when (BS.isPrefixOf "\x00" b) $ Left $ name <> " has a leading zero"
      pure (fromBE b)
    extension [] = Right Nothing
    extension [bal, slot] = do
      blockAccessListHash <- hash "blockAccessListHash" bal
      slotNumber <- uint "slotNumber" 8 slot
      pure $ Just HeaderExtension{..}
    extension _ = Left "Unexpected trailing header fields"
decodeHeader _ = Left "Expected a block header list of 21 or 23 fields"

encodeHeader :: Header -> RLP
encodeHeader Header{..} = List $
  [ hash parentHash, hash uncleHash, BS (word160Bytes coinbase)
  , hash stateRoot, hash transactionsTrie, hash receiptTrie, BS bloom
  , rlpWord256 difficulty, uint number, uint gasLimit, uint gasUsed, uint timestamp
  , BS extraData, hash mixHash, BS (octetsFull 7 (fromIntegral nonce))
  , rlpWord256 baseFeePerGas, hash withdrawalsRoot, uint blobGasUsed, uint excessBlobGas
  , hash parentBeaconBlockRoot, hash requestsHash
  ] <> case extension of
    Nothing -> []
    Just HeaderExtension{..} -> [hash blockAccessListHash, uint slotNumber]
  where
    hash = BS . word256Bytes
    uint = BS . asBE

headerHash :: Header -> W256
headerHash = keccak' . rlpencode . encodeHeader

-- | EIP-7934: the entire encoded block, including the outer RLP list prefix.
validateBlockSize :: Int -> Either String ()
validateBlockSize size =
  unless (0 <= size && size <= 10_485_760 - 2_097_152) $ Left "Invalid block RLP size"

data HeaderError
  = InvalidHeaderFormat
  | MissingAccessListHash
  | InvalidParentHash
  | InvalidBlockNumber
  | InvalidTimestamp
  | InvalidBloom
  | ExtraDataTooBig
  | InvalidDifficulty
  | InvalidNonce
  | InvalidUncleHash
  | InvalidGasLimit
  | InvalidGasUsed
  | InvalidBaseFee
  | IncorrectExcessBlobGas
  | IncorrectBlobGasUsed
  | BlobGasAboveLimit
  | BlobCalculationError String
  deriving (Eq, Show)

-- | Validate the child against its parent using the child's
-- schedule. The caller must also reject nonempty ommers and compare the
-- commitments and actual gas usage (including blob gas) with the body.
validateHeader :: BlobSchedule -> Header -> Header -> Either HeaderError ()
validateHeader schedule parent child = do
  _ <- validateParent schedule parent child
  validateDeclaredBlobGas schedule child

-- Block execution checks blob usage after admitting the transactions.
-- An actual excess is a transaction error even when the header reports
-- the same excess; a false declaration is a header error.
validateParent :: BlobSchedule -> Header -> Header -> Either HeaderError HeaderExtension
validateParent schedule parent child = do
  extension <- maybe (Left InvalidHeaderFormat) Right child.extension
  unless (child.parentHash == headerHash parent) $ Left InvalidParentHash
  unless (toInteger child.number == toInteger parent.number + 1) $ Left InvalidBlockNumber
  unless (child.timestamp > parent.timestamp) $ Left InvalidTimestamp
  unless (BS.length child.bloom == 256) $ Left InvalidBloom
  when (BS.length child.extraData > 32) $ Left ExtraDataTooBig
  unless (child.difficulty == 0) $ Left InvalidDifficulty
  unless (child.nonce == 0) $ Left InvalidNonce
  unless (child.uncleHash == keccak' (rlpencode (List []))) $ Left InvalidUncleHash
  validateGas parent child
  excess <- first BlobCalculationError $
    calcExcessBlobGas schedule parent.excessBlobGas parent.blobGasUsed parent.baseFeePerGas
  unless (child.excessBlobGas == excess) $ Left IncorrectExcessBlobGas
  pure extension

validateDeclaredBlobGas :: BlobSchedule -> Header -> Either HeaderError ()
validateDeclaredBlobGas schedule child = do
  when (child.blobGasUsed > schedule.maxBlobs * gasPerBlob) $ Left BlobGasAboveLimit
  unless (child.blobGasUsed `mod` gasPerBlob == 0) $ Left IncorrectBlobGasUsed

-- | EIP-1559. Use unbounded intermediates for both limit and fee arithmetic.
-- The pinned fork.py:check_gas_limit has no extra 2^63 - 1 cap.
validateGas :: Header -> Header -> Either HeaderError ()
validateGas parent child = do
  when (child.gasUsed > child.gasLimit) $ Left InvalidGasUsed
  when (child.gasLimit < 5000) $ Left InvalidGasLimit
  when (abs (toInteger child.gasLimit - limit) >= limit `div` 1024) $ Left InvalidGasLimit
  unless (toInteger child.baseFeePerGas == expectedFee) $ Left InvalidBaseFee
  where
    limit = toInteger parent.gasLimit
    target = limit `div` 2
    used = toInteger parent.gasUsed
    fee = toInteger parent.baseFeePerGas
    delta = fee * abs (used - target) `div` target `div` 8
    expectedFee = case compare used target of
      EQ -> fee
      GT -> fee + max 1 delta
      LT -> fee - delta

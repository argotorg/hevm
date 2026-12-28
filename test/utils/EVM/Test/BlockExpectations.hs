-- | Decoded JSON expectations and the separately supplied access list.
-- Neither supplies any transaction or state to the block executor.
module EVM.Test.BlockExpectations (parseHeader, parseAccessList, ExpectedBlock, checkBlock) where

import Control.Monad (forM_, unless, when, zipWithM)
import Data.Aeson (FromJSON(..), (.:), (.:!))
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types qualified as JSON
import Data.Bits (FiniteBits, finiteBitSize)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Text qualified as Text
import Data.Word (Word64)

import EVM.Block.Header (Header(..), HeaderExtension(..), headerHash)
import EVM.Commitments (ConcreteLog(..), encodeReceipt, logsBloom)
import EVM.RLP (RLP(..), rlpAddrFull, rlpList, rlpWord256)
import EVM.Transaction (Transaction, TxType(..))
import EVM.Transaction qualified as Tx
import EVM.Types (Addr, ByteStringS(..), W256, fromBE, keccak', word)

type Withdrawal = (Word64, Word64, Addr, Word64)

data ExpectedBlock = ExpectedBlock
  { header :: Header
  , transactions :: [Transaction]
  , withdrawals :: [Withdrawal]
  , receipts :: Maybe [ByteString]
  } deriving Show

bytes :: JSON.Value -> JSON.Parser ByteString
bytes value@(JSON.String s) | "0x" `Text.isPrefixOf` s = do
  ByteStringS bs <- parseJSON value
  pure bs
bytes _ = fail "Expected 0x-prefixed bytes"

fixed :: Int -> JSON.Value -> JSON.Parser ByteString
fixed size value = do
  bs <- bytes value
  unless (BS.length bs == size) $ fail $ "Expected " <> show size <> " bytes"
  pure bs

hash :: JSON.Value -> JSON.Parser W256
hash = fmap word . fixed 32

address :: JSON.Value -> JSON.Parser Addr
address = fmap fromBE . fixed 20

-- Fixture quantities are ZeroPaddedHexNumber, not JSON-RPC quantities.
uint :: forall a. (FiniteBits a, Integral a) => JSON.Value -> JSON.Parser a
uint value = do
  bs <- bytes value
  let width = finiteBitSize (0 :: a) `div` 8
  when (BS.null bs || BS.length bs > width) $ fail $ "Expected 1 to " <> show width <> " bytes"
  when (BS.length bs > 1 && BS.isPrefixOf "\x00" bs) $ fail "Non-minimal padded quantity"
  pure $! fromBE bs

field :: JSON.Object -> JSON.Key -> (JSON.Value -> JSON.Parser a) -> JSON.Parser a
field obj key parse = JSON.explicitParseField parse obj key

-- Preserve the supplied ordering and all duplicates. This is a separate
-- input (not in the block RLP), including in negative fixtures. Encode
-- it directly from JSON, independently of the execution-side builder.
parseAccessList :: JSON.Object -> JSON.Parser ByteString
parseAccessList obj = rlpList <$> field obj "blockAccessList" (JSON.listParser entry)
  where
    entry = JSON.withObject "AccountChanges" $ \account ->
      List <$> sequence
        [ rlpAddrFull <$> field account "address" address
        , items account "storageChanges" storageChange
        , items account "storageReads" scalar
        , changes account "balanceChanges" "postBalance" scalar
        , changes account "nonceChanges" "postNonce" scalar
        , changes account "codeChanges" "newCode" (fmap BS . bytes)
        ]
    storageChange = JSON.withObject "StorageChanges" $ \change ->
      List <$> sequence
        [ field change "slot" scalar
        , changes change "slotChanges" "postValue" scalar
        ]
    scalar = fmap rlpWord256 . uint
    items o key parser = List <$> field o key (JSON.listParser parser)
    changes o key value parse = items o key $ JSON.withObject "Change" $ \change ->
      List <$> sequence [field change "blockAccessIndex" scalar, field change value parse]

parseHeader :: JSON.Value -> JSON.Parser Header
parseHeader = JSON.withObject "FixtureHeader" $ \obj -> do
  parentHash <- field obj "parentHash" hash
  uncleHash <- field obj "uncleHash" hash
  coinbase <- field obj "coinbase" address
  stateRoot <- field obj "stateRoot" hash
  transactionsTrie <- field obj "transactionsTrie" hash
  receiptTrie <- field obj "receiptTrie" hash
  bloom <- field obj "bloom" (fixed 256)
  difficulty <- field obj "difficulty" uint
  number <- field obj "number" uint
  gasLimit <- field obj "gasLimit" uint
  gasUsed <- field obj "gasUsed" uint
  timestamp <- field obj "timestamp" uint
  extraData <- field obj "extraData" bytes
  mixHash <- field obj "mixHash" hash
  nonce <- field obj "nonce" (fmap fromBE . fixed 8)
  baseFeePerGas <- field obj "baseFeePerGas" uint
  withdrawalsRoot <- field obj "withdrawalsRoot" hash
  blobGasUsed <- field obj "blobGasUsed" uint
  excessBlobGas <- field obj "excessBlobGas" uint
  parentBeaconBlockRoot <- field obj "parentBeaconBlockRoot" hash
  requestsHash <- field obj "requestsHash" hash
  extension <- if KeyMap.member "blockAccessListHash" obj || KeyMap.member "slotNumber" obj
    then Just <$> (HeaderExtension <$> field obj "blockAccessListHash" hash <*> field obj "slotNumber" uint)
    else pure Nothing
  let header = Header{..}
  expected <- field obj "hash" hash
  unless (expected == headerHash header) $ fail "Fixture header hash mismatch"
  pure header

instance FromJSON ExpectedBlock where
  parseJSON = JSON.withObject "FixtureBlock" $ \obj -> do
    header <- field obj "blockHeader" parseHeader
    blockNumber <- obj .: "blocknumber"
    unless (blockNumber == show header.number) $ fail "blocknumber differs from blockHeader.number"
    uncles <- obj .: "uncleHeaders" :: JSON.Parser [JSON.Value]
    unless (null uncles) $ fail "Nonempty uncleHeaders"
    transactions <- field obj "transactions" (JSON.listParser parseTransaction)
    withdrawals <- field obj "withdrawals" (JSON.listParser parseWithdrawal)
    -- The pin omits receipts on some blocks, even with transactions. An
    -- explicit null or a partial list must not be mistaken for an omission.
    receipts <- traverse (parseReceipts transactions) =<< obj .:! "receipts"
    pure ExpectedBlock{..}
    where
      parseReceipts txs items = do
        unless (length items == length txs) $ fail "Fixture receipt count mismatch"
        let parse (i, tx) item = parseReceipt tx item JSON.<?> JSON.Index i
        zipWithM parse (zip [0..] txs) items JSON.<?> JSON.Key "receipts"

parseWithdrawal :: JSON.Value -> JSON.Parser Withdrawal
parseWithdrawal = JSON.withObject "FixtureWithdrawal" $ \obj ->
  (,,,) <$> field obj "index" uint
        <*> field obj "validatorIndex" uint
        <*> field obj "address" address
        <*> field obj "amount" uint

-- The general transaction parser also accepts RPC-style inputs. Require the
-- fixture's explicit type, signature metadata and matching envelope fields.
parseTransaction :: JSON.Value -> JSON.Parser Transaction
parseTransaction = JSON.withObject "FixtureTransaction" $ \obj -> do
  tx <- parseJSON (JSON.Object obj)
  ty <- field obj "type" uint
  unless (ty == Tx.txTypeByte tx.txtype) $ fail "Transaction type mismatch"
  cid <- field obj "chainId" uint
  -- Unprotected legacy signatures do not encode a chain ID. Their fixture
  -- chainId is metadata, not the zero used by the wire decoder.
  case tx.txtype of
    LegacyTransaction{} | tx.v == 27 || tx.v == 28 -> pure ()
    _ -> unless (cid == tx.chainId) $ fail "Transaction chainId mismatch"
  sender <- field obj "sender" address
  unless (Just sender == Tx.sender tx) $ fail "Transaction sender mismatch"
  let dynamic = ["accessList", "maxPriorityFeePerGas", "maxFeePerGas"]
      envelope = case tx.txtype of
        LegacyTransaction{} -> ["gasPrice"]
        AccessListTransaction{} -> ["gasPrice", "accessList"]
        EIP1559Transaction{} -> dynamic
        EIP4844Transaction{} -> dynamic <> ["maxFeePerBlobGas", "blobVersionedHashes"]
        EIP7702Transaction{} -> dynamic <> ["authorizationList"]
      common = ["type", "chainId", "nonce", "gasLimit", "to", "value", "data", "v", "r", "s", "sender"]
  forM_ (KeyMap.toList obj) $ \(key, value) -> do
    unless (key `elem` (common <> envelope)) $ fail $ "Unexpected transaction field " <> show key
    -- Tx.quantity also accepts decimal and Haskell Read syntax. Only the
    -- fixture's hex representation is expected here.
    case value of
      JSON.String "" | key == "to" -> pure ()
      JSON.String s | key `elem` ["to", "data", "sender"] ->
        unless ("0x" `Text.isPrefixOf` s) $ fail $ "Missing 0x prefix in " <> show key
      JSON.String _ -> () <$ uint @W256 value
      _ -> pure ()
  case tx.txtype of
    EIP7702Transaction _ auths -> do
      entries <- obj .: "authorizationList"
      forM_ (zip entries auths) $ \(entry, auth) -> do
        -- The pin serializes both names; Tx checks that they agree.
        unless (KeyMap.member "v" entry && KeyMap.member "yParity" entry) $
          fail "Missing authorization v or yParity"
        when (KeyMap.member "signer" entry) $ do
          signer <- field entry "signer" address
          -- EELS can retain the original signer after deliberately corrupting
          -- a tuple's signature. Only a recoverable authority can be checked.
          forM_ (Tx.authority auth) $ \recovered ->
            unless (signer == recovered) $ fail "Authorization signer mismatch"
    _ -> pure ()
  pure tx

parseLog :: JSON.Value -> JSON.Parser ConcreteLog
parseLog = JSON.withObject "FixtureTransactionLog" $ \obj ->
  ConcreteLog <$> field obj "address" address
              <*> field obj "topics" (JSON.listParser hash)
              <*> field obj "data" bytes

parseReceipt :: Transaction -> JSON.Value -> JSON.Parser ByteString
parseReceipt tx = JSON.withObject "FixtureTransactionReceipt" $ \obj -> do
  txHash <- field obj "transactionHash" hash
  unless (txHash == keccak' (Tx.encodeTransaction tx)) $ fail "Receipt transactionHash mismatch"
  ty <- field obj "type" uint
  unless (ty == Tx.txTypeByte tx.txtype) $ fail "Receipt type mismatch"
  when (KeyMap.member "postState" obj) $ fail "Unexpected pre-Byzantium receipt postState"
  status <- obj .: "status"
  cumulative <- field obj "cumulativeGasUsed" uint
  logs <- field obj "logs" (JSON.listParser parseLog)
  bloom <- field obj "bloom" (fixed 256)
  unless (bloom == logsBloom logs) $ fail "Receipt bloom differs from logs"
  rlp <- field obj "rlp" bytes
  unless (rlp == encodeReceipt ty status cumulative logs) $ fail "Receipt RLP differs from fields"
  pure rlp

-- | Compare with the decoded block and the raw receipt envelopes in block
-- order. The runner checks the wire ommers and all header commitments.
checkBlock :: ExpectedBlock -> Header -> [Transaction] -> [Withdrawal] -> [ByteString] -> Either String ()
checkBlock expected header txs withdrawals receipts = do
  unless (expected.header == header) $ Left "Block header differs from fixture"
  compareList "Transaction" expected.transactions txs
  compareList "Withdrawal" expected.withdrawals withdrawals
  unless (length txs == length receipts) $ Left "Executed receipt count differs from transaction count"
  forM_ expected.receipts $ \rs -> compareList "Receipt" rs receipts
  where
    compareList name want got = do
      unless (length want == length got) $ Left $ name <> " count differs from fixture"
      forM_ (zip [0 :: Int ..] (zip want got)) $ \(i, (x, y)) ->
        unless (x == y) $ Left $ name <> " " <> show i <> " differs from fixture"

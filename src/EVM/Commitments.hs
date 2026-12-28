-- | Ethereum trie commitments, receipts and log blooms for concrete blocks.
module EVM.Commitments
  ( orderedTrieRoot
  , stateRoot
  , ConcreteLog(..)
  , concreteLog
  , logsBloom
  , encodeReceipt
  ) where

import Data.Bifunctor (first)
import Data.Bits ((.&.), (.|.), bit, toIntegralSized)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Vector.Unboxed qualified as V
import Data.Word (Word8, Word64)

import EVM.Expr (maybeLitWordSimp)
import EVM.RLP
import EVM.Types

-- | Transactions, receipts and withdrawals are keyed by RLP of their
-- zero-based index in the block. The values are already encoded envelopes.
orderedTrieRoot :: [ByteString] -> W256
orderedTrieRoot = trieRoot . zip [rlpencode (BS (asBE i)) | i <- [0 :: Int ..]]

-- | Commit every account present in the supplied, finalized world. Deleting
-- touched empty accounts is a state transition, not a trie encoding rule.
stateRoot :: Map (Expr EAddr) Contract -> Either String W256
stateRoot world = trieRoot <$> traverse account (Map.toList world)
  where
    account :: (Expr EAddr, Contract) -> Either String (ByteString, ByteString)
    account (LitAddr addr, c) = do
      value <- first (\reason -> show addr <> ": " <> reason) (encodeAccount c)
      pure (keccakBytes (word160Bytes addr), value)
    account _ = Left "symbolic account address"

encodeAccount :: Contract -> Either String ByteString
encodeAccount c = do
  nonce <- maybe (Left "unknown nonce") Right c.nonce
  balance <- case c.balance of
    Lit b -> Right b
    _ -> Left "symbolic balance"
  code <- case c.code of
    RuntimeCode (ConcreteRuntimeCode bytes) -> Right bytes
    _ -> Left "expected concrete runtime code"
  storage <- case c.storage of
    ConcreteStore slots | not c.chainStorage -> Right slots
    _ -> Left "expected complete concrete storage"
  pure $ rlpList
    [ BS (asBE nonce)
    , rlpWord256 balance
    , BS (word256Bytes (storageRoot storage))
    , BS (keccakBytes code)
    ]

storageRoot :: Map W256 W256 -> W256
storageRoot slots = trieRoot
  [ (keccakBytes (word256Bytes key), rlpencode (rlpWord256 value))
  | (key, value) <- Map.toList slots, value /= 0
  ]

-- Keys are unique and already hashed for the two secure tries. The root is
-- always hashed, even when it is empty or small enough to embed as a child.
trieRoot :: [(ByteString, ByteString)] -> W256
trieRoot = keccak' . rlpencode . node . map (first unpackNibbles)

node :: [([Nibble], ByteString)] -> RLP
node [] = BS ""
node [(path, value)] = List [compact True path, BS value]
node entries@((path, _) : rest)
  | not (null prefix) = List [compact False prefix, child suffixes]
  | otherwise = List ([branchChild n | n <- [0..15]] ++ [BS value])
  where
    prefix = foldl' commonPrefix path (map fst rest)
    suffixes = map (first (drop (length prefix))) entries
    children = Map.fromListWith (++) [(n, [(ks, v)]) | (n:ks, v) <- entries]
    branchChild n = maybe (BS "") child (Map.lookup n children)
    value = fromMaybe "" (lookup [] entries)

commonPrefix :: [Nibble] -> [Nibble] -> [Nibble]
commonPrefix (x:xs) (y:ys) | x == y = x : commonPrefix xs ys
commonPrefix _ _ = []

-- Hex-prefix encoding: the flag nibble carries the leaf and odd-length bits.
compact :: Bool -> [Nibble] -> RLP
compact leaf path = BS $ packNibbles $
  if odd (length path) then (flag + 1) : path else flag : 0 : path
  where flag = if leaf then 2 else 0

-- Embed a short child as a nested RLP list, not an RLP byte string.
child :: [([Nibble], ByteString)] -> RLP
child entries
  | BS.length encoded < 32 = n
  | otherwise = BS (keccakBytes encoded)
  where
    n = node entries
    encoded = rlpencode n

-- | Emitter, ordered topics and raw event data, in receipt field order.
data ConcreteLog = ConcreteLog Addr [W256] ByteString
  deriving (Eq, Show)

concreteLog :: Expr Log -> Either String ConcreteLog
concreteLog (LogEntry emitter payload topics) = do
  addr <- maybe (Left "expected concrete log address") Right (maybeLitWordSimp emitter >>= toIntegralSized)
  bytes <- case payload of
    ConcreteBuf bs -> Right bs
    _ -> Left "symbolic log data"
  topicValues <- maybe (Left "symbolic log topic") Right (traverse maybeLitWordSimp topics)
  pure (ConcreteLog addr topicValues bytes)
concreteLog _ = Left "expected a concrete log entry"

-- | Each address or topic selects three bits, numbered from the low bit
-- of the last byte of the 2048-bit bloom. Log data is not included.
logsBloom :: [ConcreteLog] -> ByteString
logsBloom [] = BS.replicate 256 0
logsBloom logs = BS.pack . V.toList $ V.accum (.|.) (V.replicate 256 0) (concatMap entries logs)
  where
    entries (ConcreteLog addr topics _) =
      positions (word160Bytes addr) <> concatMap (positions . word256Bytes) topics
    positions bytes =
      [ (255 - i `div` 8, bit (i `mod` 8))
      | offset <- [0, 2, 4]
      , let i = fromBE (BS.take 2 (BS.drop offset digest)) .&. 0x7ff
      ]
      where digest = keccakBytes bytes

-- | Encode logs in chronological order (reverse the VM's newest-first
-- list before calling). Type zero denotes a legacy receipt with no prefix.
encodeReceipt :: Word8 -> Bool -> Word64 -> [ConcreteLog] -> ByteString
encodeReceipt txType succeeded cumulativeGas logs =
  if txType == 0 then payload else BS.cons txType payload
  where
    payload = rlpList
      [ rlpWord256 (if succeeded then 1 else 0)
      , BS (asBE cumulativeGas)
      , BS (logsBloom logs)
      , List (map encodeLog logs)
      ]
    encodeLog (ConcreteLog addr topics bytes) = List
      [ BS (word160Bytes addr), List (map (BS . word256Bytes) topics), BS bytes ]

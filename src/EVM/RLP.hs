module EVM.RLP where

import EVM.Types
import Data.Bits (shiftR)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Witch (into, unsafeInto)

data RLP = BS ByteString | List [RLP] deriving Eq

instance Show RLP where
  show (BS str) = show (ByteStringS str)
  show (List list) = show list

-- | Decode exactly one canonical RLP item. Each open list keeps its
-- remaining siblings outside the slice being parsed, so a malformed child
-- cannot consume bytes past its parent. The explicit stack also keeps deep
-- nesting off the call stack.
decodeRLP :: ByteString -> Either String RLP
decodeRLP input = item input []
  where
    item :: ByteString -> [([RLP], ByteString)] -> Either String RLP
    item bytes stack = case BS.uncons bytes of
      Nothing -> Left "RLP: missing item"
      Just (tag, rest)
        | tag < 0x80 -> finish (BS (BS.take 1 bytes)) rest stack
        | tag == 0x81, Just (b, _) <- BS.uncons rest, b < 0x80 ->
            Left "RLP: non-minimal single byte"
        | tag < 0xb8 -> short False (into tag - 0x80) rest stack
        | tag < 0xc0 -> long False (into tag - 0xb7) rest stack
        | tag < 0xf8 -> short True (into tag - 0xc0) rest stack
        | otherwise  -> long True (into tag - 0xf7) rest stack

    long isList width bytes stack
      | BS.length bytes < width = Left "RLP: truncated length"
      | BS.isPrefixOf "\x00" prefix = Left "RLP: leading zero in length"
      | size < 56 = Left "RLP: non-minimal long form"
      -- Check against the available input before narrowing to Int.
      | size > toInteger (BS.length body) = Left "RLP: truncated payload"
      | otherwise = payload isList (fromInteger size) body stack
      where
        (prefix, body) = BS.splitAt width bytes
        size = fromBE prefix

    short isList size bytes stack
      | size > BS.length bytes = Left "RLP: truncated payload"
      | otherwise = payload isList size bytes stack

    payload isList size bytes stack
      | not isList = finish (BS content) rest stack
      | size == 0 = finish (List []) rest stack
      | otherwise = item content (([], rest) : stack)
      where (content, rest) = BS.splitAt size bytes

    finish x rest []
      | BS.null rest = Right x
      | otherwise = Left "RLP: trailing bytes"
    finish x rest ((items, after) : stack)
      | BS.null rest = finish (List (reverse (x : items))) after stack
      | otherwise = item rest ((x : items, after) : stack)

rlpdecode :: ByteString -> Maybe RLP
rlpdecode = either (const Nothing) Just . decodeRLP

-- | Integer minimality is a property of the field, not of arbitrary RLP
-- byte strings. Zero is empty, and the field width is measured in bytes.
decodeRLPInteger :: String -> Int -> RLP -> Either String W256
decodeRLPInteger field width (BS bytes)
  | BS.isPrefixOf "\x00" bytes = Left (field <> ": leading zero in integer")
  | BS.length bytes > min 32 width = Left (field <> ": integer too large")
  | otherwise = Right $! word bytes
decodeRLPInteger field _ (List _) = Left (field <> ": expected integer")

rlpencode :: RLP -> ByteString
rlpencode (BS bs) = if BS.length bs == 1 && BS.head bs < 128 then bs
                    else encodeLen 128 bs
rlpencode (List items) = encodeLen 192 (mconcat $ map rlpencode items)

encodeLen :: Int -> ByteString -> ByteString
encodeLen offset bs =
  if BS.length bs <= 55 then prefix (BS.length bs) <> bs
  else prefix lenLen <> lenBytes <> bs
  where
    lenBytes = asBE $ BS.length bs
    prefix n = BS.singleton $ unsafeInto $ offset + n
    lenLen = BS.length lenBytes + 55

rlpList :: [RLP] -> ByteString
rlpList n = rlpencode $ List n

octets :: W256 -> ByteString
octets x =
  BS.pack $ dropWhile (== 0) [fromIntegral (shiftR x (8 * i)) | i <- reverse [0..31]]

octetsFull :: Int -> W256 -> ByteString
octetsFull n x =
  BS.pack $ [fromIntegral (shiftR x (8 * i)) | i <- reverse [0..n]]

octets160 :: Addr -> ByteString
octets160 x =
  BS.pack $ dropWhile (== 0) [fromIntegral (shiftR x (8 * i)) | i <- reverse [0..19]]

rlpWord256 :: W256 -> RLP
rlpWord256 0 = BS mempty
rlpWord256 n = BS $ octets n

rlpWordFull :: W256 -> RLP
rlpWordFull = BS . octetsFull 31

rlpAddrFull :: Addr -> RLP
rlpAddrFull = BS . octetsFull 19 . into

rlpWord160 :: Addr -> RLP
rlpWord160 0 = BS mempty
rlpWord160 n = BS $ octets160 n

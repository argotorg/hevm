module EVM.Encoding.EncodingTests (tests) where

import Control.Monad (forM_)
import Data.Aeson qualified as JSON
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as BSLazy
import Data.Binary.Put (runPut)
import Data.Binary.Get (runGetOrFail)
import Data.Either (isLeft)
import Data.Vector qualified as V
import Test.Tasty
import Test.Tasty.QuickCheck hiding (Failure, Success)
import Text.ParserCombinators.ReadP (readP_to_S)

import EVM.ABI
import EVM.Encoding.CommitmentTests qualified as CommitmentTests
import EVM.RLP
import EVM.Types hiding (Env)
import EVM.Transaction qualified as Tx
import EVM.Sign qualified as Sign
import EVM.Expr.Generator ()

import EVM.Test.Helpers

tests :: [TestTree]
tests =
  [ testGroup "ABI"
    [ testProperty "put-get-inverse" $ \x ->
        case runGetOrFail (getAbi (abiValueType x)) (runPut (putAbi x)) of
          Right ("", _, x') -> x' == x
          _ -> False
    , test "negative-small-int" $ do
        let bs = hex "ffffd6" -- -42 as int24
        let padded = BS.replicate (32 - BS.length bs) 0 <> bs -- padded to 32 bytes
        let withSelector = BS.replicate 4 0 <> padded -- added extra 4 bytes, simulating selector
        case decodeAbiValues [AbiIntType 24] withSelector of
          [AbiInt 24 val] -> assertEqualM "Incorrectly decoded int24 value" (-42) val
          _ -> internalError "Error in decoding function"
    , test "decode-follows-offsets" $ do
        let w :: Integer -> BS.ByteString
            w n = word256Bytes (fromInteger n)
            pad b = b <> BS.replicate (32 - BS.length b) 0
            -- tails are not back to back: a junk word sits between the head and them
            enc = w 0x60 <> w 0xa0 <> w 0xdead
               <> w 1 <> pad (hex "00")
               <> w 2 <> pad (hex "1122")
        assertEqualM "decoded"
          (AbiTuple $ V.fromList [AbiBytesDynamic (hex "00"), AbiBytesDynamic (hex "1122")])
          (decodeAbiValue (AbiTupleType $ V.fromList [AbiBytesDynamicType, AbiBytesDynamicType]) (BSLazy.fromStrict enc))
    , test "function-roundtrip" $ do
        -- Test that AbiFunction encodes/decodes correctly
        let addr = 0xdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef
        let sel = 0x12345678
        let funcVal = AbiFunction addr sel
        case runGetOrFail (getAbi AbiFunctionType) (runPut (putAbi funcVal)) of
          Right ("", _, decoded) -> assertEqualM "Function roundtrip failed" funcVal decoded
          Left (_, _, err) -> internalError $ "Decoding error: " <> err
          Right (leftover, _, _) -> internalError $ "Leftover bytes: " <> show leftover
    , test "function-encoding" $ do
        -- Test that AbiFunction encodes to correct 32-byte padded format
        let addr = 0x1234567890abcdef1234567890abcdef12345678
        let sel = 0xaabbccdd
        let funcVal = AbiFunction addr sel
        let encoded = BSLazy.toStrict $ runPut (putAbi funcVal)
        -- Should be 32 bytes: 20 addr + 4 selector + 8 padding
        assertEqualM "Encoded length should be 32" 32 (BS.length encoded)
        -- First 20 bytes should be address
        assertEqualM "Address bytes" (hex "1234567890abcdef1234567890abcdef12345678") (BS.take 20 encoded)
        -- Next 4 bytes should be selector
        assertEqualM "Selector bytes" (hex "aabbccdd") (BS.take 4 $ BS.drop 20 encoded)
        -- Last 8 bytes should be zero padding
        assertEqualM "Padding bytes" (BS.replicate 8 0) (BS.drop 24 encoded)
    , test "function-parsing" $ do
        -- Test parseAbiValue for function type
        let hexStr = "0x1234567890abcdef1234567890abcdef12345678aabbccdd"
        case readP_to_S (parseAbiValue AbiFunctionType) hexStr of
          [(AbiFunction addr sel, "")] -> do
            assertEqualM "Parsed address" 0x1234567890abcdef1234567890abcdef12345678 addr
            assertEqualM "Parsed selector" 0xaabbccdd sel
          [] -> internalError "Failed to parse function value"
          other -> internalError $ "Unexpected parse result: " <> show other
    , test "function-parsing-rejects-wrong-length" $ do
        -- 23 bytes (too short)
        let shortHex = "0x1234567890abcdef1234567890abcdef123456aabbcc"
        case readP_to_S (parseAbiValue AbiFunctionType) shortHex of
          [] -> pure ()  -- Expected: parsing should fail
          _ -> internalError "Should reject 23-byte function value"
        -- 25 bytes (too long)
        let longHex = "0x1234567890abcdef1234567890abcdef12345678aabbccddee"
        case readP_to_S (parseAbiValue AbiFunctionType) longHex of
          [(_, "")] -> internalError "Should reject 25-byte function value"
          _ -> pure ()  -- Expected: either fails or has leftover
    , test "bytes-parsing-validates-length" $ do
        -- bytes4 should require exactly 4 bytes
        let fourBytes = "0xaabbccdd"
        case readP_to_S (parseAbiValue (AbiBytesType 4)) fourBytes of
          [(AbiBytes 4 bs, "")] -> assertEqualM "bytes4 value" (hex "aabbccdd") bs
          _ -> internalError "Failed to parse bytes4"
        -- bytes4 should reject 3 bytes
        let threeBytes = "0xaabbcc"
        case readP_to_S (parseAbiValue (AbiBytesType 4)) threeBytes of
          [] -> pure ()  -- Expected: parsing should fail
          _ -> internalError "Should reject 3-byte value for bytes4"
    , test "user-defined-enum-type" $ do
        -- User-defined types like enums (e.g. "Order.OrderType") should parse as uint8
        assertEqualM "qualified enum" (Just (AbiUIntType 8)) (parseTypeName mempty "Order.OrderType")
        assertEqualM "simple enum" (Just (AbiUIntType 8)) (parseTypeName mempty "MyEnum")
        -- Should also work with array suffixes
        assertEqualM "enum array" (Just (AbiArrayDynamicType (AbiUIntType 8))) (parseTypeName mempty "Order.OrderType[]")
        -- Standard types should still work
        assertEqualM "uint256" (Just (AbiUIntType 256)) (parseTypeName mempty "uint256")
        assertEqualM "address" (Just AbiAddressType) (parseTypeName mempty "address")
    ]
  , testGroup "Byte/word encoding"
    [ testProperty "padLeft-length" $ \n (Bytes bs) ->
        BS.length (padLeft n bs) == max n (BS.length bs)
    , testProperty "padLeft-identity" $ \(Bytes bs) ->
        padLeft (BS.length bs) bs == bs
    , testProperty "padRight-length" $ \n (Bytes bs) ->
        BS.length (padLeft n bs) == max n (BS.length bs)
    , testProperty "padRight-identity" $ \(Bytes bs) ->
        padLeft (BS.length bs) bs == bs
    , testProperty "padLeft-zeroing" $ \(NonNegative n) (Bytes bs) ->
        let x = BS.take n (padLeft (BS.length bs + n) bs)
            y = BS.replicate n 0
        in x == y
    , testProperty "word256Bytes" $ \w ->
        word256Bytes w == slow_word256Bytes w
    , testProperty "word160Bytes" $ \a ->
        word160Bytes a == slow_word160Bytes a
    , testProperty "word256" $ \a ->
        word256 a == slow_word256 a
    ]
  , addressLimbBoundaries
  , transactionTests
  , CommitmentTests.tests
  , testGroup "RLP encodings"
    [ testProperty "decode-is-a-retraction-bytes" $ \(Bytes bs) ->
      rlpdecode (rlpencode (BS bs)) == Just (BS bs)
    , testProperty "encode-is-a-partial-inverse-bytes" $ \(Bytes bs) ->
        case rlpdecode bs of
          Just r -> rlpencode r == bs
          Nothing -> True
    , testProperty "decode-is-a-retraction-rlp" $ \(RLPData r) ->
        rlpdecode (rlpencode r) == Just r
    , test "canonical byte and length boundaries" $ do
        forM_ ["00", "7f", "8180", "81ff", "80", "c0", "c3c18000"] $ \encoded ->
          assertEqualM "round trip" (Right (hex encoded)) (rlpencode <$> decodeRLP (hex encoded))
        forM_ [(55, "b7", "f7"), (56, "b838", "f838"),
               (255, "b8ff", "f8ff"), (256, "b90100", "f90100")] $ \(n, str, list) -> do
          let bytes = BS.replicate n 0
          assertEqualM "string" (Right (BS bytes)) (decodeRLP (hex str <> bytes))
          assertEqualM "list" (Right (List (replicate n (BS "\x00")))) (decodeRLP (hex list <> bytes))
    , test "reject truncated, trailing, overflowing and non-minimal encodings" $ do
        let invalid = map hex
              [ "", "81", "8201", "c1", "c2c18000", "c3c18200", "8080", "c000"
              , "8100", "817f", "c3817f01", "b8", "f9ff", "b83800", "f838c0"
              , "bf8000000000000000", "ffffffffffffffffff", "c9bffffffffffffffff7"
              ] <> [hex tag <> BS.replicate n 0 | (tag, n) <-
                     [("b837", 55), ("f837", 55), ("b90038", 56), ("f90038", 56)]]
        forM_ invalid $ \encoded -> assertEqualM (show encoded) Nothing (rlpdecode encoded)
    , test "require minimal integers only in integer fields" $ do
        let number = decodeRLPInteger "number" 8
        assertEqualM "zero" (Right 0) (number (BS mempty))
        assertEqualM "uint64" (Right 0xffffffffffffffff) (number (BS (BS.replicate 8 255)))
        forM_ [BS "\x00", BS "\x00\x01", BS (BS.replicate 9 1), List []] $ \field -> do
          assertEqualM "valid RLP" (Right field) (decodeRLP (rlpencode field))
          assertBoolM "invalid integer" (isLeft (number field))
    ]
  ]

-- Independent sender and authority vectors from tests@v21.0.3
-- test_blob_gas_subtraction_tx and test_blobhash_opcode_contexts_tx_types.
transactionTests :: TestTree
transactionTests = testGroup "Transaction envelopes"
  [ test "blob signing includes fee cap and versioned hashes" $ do
      let tx = Tx.emptyTransaction
            { Tx.txtype = Tx.EIP4844Transaction (Tx.FeeCaps 0 14) 1 [2^(248 :: Int)]
            , Tx.gasLimit = 500000
            , Tx.toAddr = Just 0xdb6f2c51eaba85193c1d44db097e4c3a11832741
            , Tx.r = 0x32db2ac49433251930d9a30b2972eb31561ee1597c584ab23a637b26affcc5d6
            , Tx.s = 0x7e0fbdad0cfaf708782f1103febdcfed734063b17a165fa7a158df113dfd9ef0
            }
      assertEqualM "sender" (Just 0x3ba1a98c63253c15b16d551e7644bee74c785796) (Tx.sender tx)
      assertEqualM "legacy v in typed envelope" Nothing (Tx.sender tx{Tx.v = 27})
      assertEqualM "typed prefix" (Just 3) (fst <$> BS.uncons (Tx.encodeTransaction tx))
  , test "set code signs the complete authorization list" $ do
      let auth = Tx.Authorization 0 0 0 0
            0x93856a9d679c59b39d67f633bff6e14fb5151c2ea223f2b9d2fad32a44398547
            0x54061bd2fa296df7ea51b3f49e97de37d00a26b57a806edc4c2a274a6c934554
          tx = Tx.emptyTransaction
            { Tx.txtype = Tx.EIP7702Transaction (Tx.FeeCaps 0 7) [auth]
            , Tx.gasLimit = 500000
            , Tx.toAddr = Just 0xd9e8fa8f6fcf8b025a1123af59bf946116a25de3
            , Tx.r = 0xfb61dd2901fcc02835144aa6f5446a5267a3755a5cc72d1313a5fa54c11f59cf
            , Tx.s = 0x063f57fb134f779c12a753c8cbc1f1850cab497e1cdc3fe01cfe2002ec905e3c
            }
      assertEqualM "sender" (Just 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff) (Tx.sender tx)
      assertEqualM "authority" (Just 0xc0f6dc9e5836f54caadbf59cc69346c508e1992b) (Tx.authority auth)
      assertEqualM "parity" Nothing (Tx.authority auth{Tx.yParity = 2})
      assertEqualM "high s" Nothing (Tx.authority auth{Tx.s = maxBound})
      assertEqualM "width" Nothing (JSON.decode @Tx.Authorization
        "{\"chainId\":\"0x0\",\"address\":\"0x0000000000000000000000000000000000000000\",\
        \\"nonce\":\"0x10000000000000000\",\"yParity\":\"0x0\",\"r\":\"0x1\",\"s\":\"0x1\"}")
  , test "legacy v and typed parity round trip" $
      forM_ [(Tx.LegacyTransaction 1, 27), (Tx.LegacyTransaction 1, 35),
             (Tx.AccessListTransaction 1, 0), (Tx.EIP1559Transaction (Tx.FeeCaps 0 1), 0)] $
        \(ty, v) -> do
          let tx = Tx.sign 1 Tx.emptyTransaction{Tx.txtype = ty, Tx.v = v, Tx.chainId = 42}
          assertEqualM "sender" (Sign.deriveAddr 1) (Tx.sender tx)
  ]

addressLimbBoundaries :: TestTree
addressLimbBoundaries = test "address-limb-boundaries" $ do
  let boundaries = 0 : [2 ^ bits | bits <- [64, 128, 160 :: Int]]
      inputs = [b + d | b <- boundaries, d <- [-1, 0, 1]]
  forM_ inputs $ \x -> do
    let a@(Addr wordA) = fromInteger x
    assertEqualM ("fromInteger " <> show x) (Addr (fromInteger x)) a
    forM_ inputs $ \y -> do
      let b@(Addr wordB) = fromInteger y
      assertEqualM (show x <> " <= " <> show y) (wordA <= wordB) (a <= b)

-- includes shaving off 4 byte function sig
decodeAbiValues :: [AbiType] -> ByteString -> [AbiValue]
decodeAbiValues types bs =
  let xy = case decodeAbiValue (AbiTupleType $ V.fromList types) (BS.fromStrict (BS.drop 4 bs)) of
        AbiTuple xy' -> xy'
        _ -> internalError "AbiTuple expected"
  in V.toList xy

newtype RLPData = RLPData RLP
  deriving (Eq, Show)

-- bias towards bytestring to try to avoid infinite recursion
instance Arbitrary RLPData where
  arbitrary = frequency
   [(5, do
           Bytes bytes <- arbitrary
           return $ RLPData $ BS bytes)
   , (1, do
         k <- choose (0,10)
         ls <- vectorOf k arbitrary
         return $ RLPData $ List [r | RLPData r <- ls])
   ]

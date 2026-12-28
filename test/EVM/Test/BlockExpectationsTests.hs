module EVM.Test.BlockExpectationsTests (tests) where

import Control.Monad (forM_)
import Data.Aeson (Value(..), toJSON)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types qualified as JSON
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Data.Word (Word64)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.Block.Header
import EVM.Commitments
import EVM.Test.BlockExpectations
import EVM.Transaction qualified as Tx
import EVM.Types (Addr, ByteStringS(..), W256, asBE, keccak', word160Bytes, word256Bytes)

tests :: TestTree
tests = testGroup "Block expectations"
  [ testCase "fixed-width header fields, quantity bounds and header hash" $ do
      let parse = JSON.parseEither parseHeader . Object
      parse headerFields @?= Right header
      forM_ (KeyMap.keys headerFields) $ \key -> reject (show key) $ parse (KeyMap.delete key headerFields)
      forM_ [ ("hash", hash 0), ("coinbase", zero), ("nonce", zero), ("bloom", zero)
            , ("number", String "0x010000000000000001"), ("gasLimit", String "-1")
            , ("timestamp", String "0x01ffffffffffffffff"), ("parentHash", zero)
            , ("baseFeePerGas", String "0x"), ("extraData", String "") ] $ \(key, value) ->
        reject (show key) $ parse (KeyMap.insert key value headerFields)
  , testCase "both extension fields required together and included in the hash" $ do
      let extended = header{extension = Just (HeaderExtension 2 maxBound)}
          fields = KeyMap.fromList [("blockAccessListHash", hash 2), ("slotNumber", max64)]
          parse = JSON.parseEither parseHeader . Object . (<> headerFields)
      parse (KeyMap.insert "hash" (hash (headerHash extended)) fields) @?= Right extended
      reject "wrong hash" $ parse fields
      reject "no slot" $ parse (KeyMap.delete "slotNumber" fields)
      reject "no BAL hash" $ parse (KeyMap.delete "blockAccessListHash" fields)
      reject "null slot" $ parse (KeyMap.singleton "slotNumber" Null)
  , testCase "compare ordered transactions, withdrawals and raw receipt envelopes" $ do
      expected <- either assertFailure pure (parseBlock block)
      let check = checkBlock expected
      check header txs withdrawals receipts @?= Right ()
      reject "header" $ check header{gasUsed = 1} txs withdrawals receipts
      reject "transaction order" $ check header (reverse txs) withdrawals receipts
      reject "withdrawal order" $ check header txs (reverse withdrawals) receipts
      reject "withdrawal count" $ check header txs [] receipts
      reject "receipt order" $ check header txs withdrawals (reverse receipts)
      reject "truncated receipts" $ check header txs withdrawals [legacyReceipt]
      reject "missing type prefix" $ check header txs withdrawals [legacyReceipt, BS.drop 1 typedReceipt]
  , testCase "absent receipt expectations still require one result per transaction" $ do
      expected <- either assertFailure pure (parseBlock (KeyMap.delete "receipts" block))
      checkBlock expected header txs withdrawals receipts @?= Right ()
      reject "missing result" $ checkBlock expected header txs withdrawals []
      forM_ [Null, toJSON [legacyFields], toJSON [typedFields, legacyFields]] $ \rs ->
        reject "bad receipt list" $ parseBlock (KeyMap.insert "receipts" rs block)
  , testCase "reject incomplete or inconsistent body and transaction metadata" $ do
      forM_ ["blockHeader", "blocknumber", "uncleHeaders", "transactions", "withdrawals"] $ \key ->
        reject (show key) $ parseBlock (KeyMap.delete key block)
      reject "uncles" $ parseBlock (KeyMap.insert "uncleHeaders" (toJSON [headerFields]) block)
      reject "block number" $ parseBlock (KeyMap.insert "blocknumber" (String "2") block)
      forM_ ["index", "validatorIndex", "amount"] $ \key -> do
        let invalid = KeyMap.insert key (String "0x010000000000000000") withdrawal
        reject (show key) $ parseBlock (KeyMap.insert "withdrawals" (toJSON [invalid]) block)
      forM_ [ KeyMap.delete "type", KeyMap.delete "sender", KeyMap.insert "sender" (bytes (word160Bytes 0))
            , KeyMap.insert "chainId" (String "0x02"), KeyMap.insert "accessList" emptyList
            , KeyMap.insert "value" (String "0") ] $ \alter ->
        reject "bad legacy transaction" $ parseBlock $
          KeyMap.insert "transactions" (toJSON [alter legacyTx, typedTx]) block
  , testCase "a skipped authorization can retain its signer's metadata" $ do
      -- Like test_top_frame_charges_delegation_is_authority, corrupt r,s
      -- without removing signer. Still check the outer transaction signature.
      let fixture r s = do
            let tuple = Tx.Authorization 0 1 0 0 r s
                tx = Tx.sign 1 transfer{Tx.txtype = Tx.EIP7702Transaction (Tx.FeeCaps 0 7) [tuple]}
                entry = KeyMap.fromList
                  [("chainId", zero), ("address", bytes (word160Bytes 1)), ("nonce", zero),
                   ("v", zero), ("yParity", zero), ("r", quantity r), ("s", quantity s),
                   ("signer", bytes (word160Bytes 0))]
                fields = KeyMap.insert "authorizationList" (toJSON [entry]) (signedFields tx <> typedTx)
            expected <- parseBlock $ KeyMap.insert "transactions" (toJSON [fields]) (KeyMap.delete "receipts" block)
            checkBlock expected header [tx] withdrawals [encodeReceipt 4 True 46000 []]
      fixture 0 0 @?= Right ()
      reject "recoverable signer differs" (fixture 1 1)
  , testCase "receipt fields must agree with logs, tx and RLP before comparison" $ do
      let invalid fields = parseBlock (KeyMap.insert "receipts" (toJSON [legacyFields, fields]) block)
      forM_ (KeyMap.keys typedFields) $ \key -> reject (show key) $ invalid (KeyMap.delete key typedFields)
      forM_ [ ("type", zero), ("transactionHash", hash 0), ("cumulativeGasUsed", zero)
            , ("status", Bool False), ("bloom", bytes (logsBloom [])), ("logs", emptyList)
            , ("postState", hash 0), ("rlp", bytes (BS.drop 1 typedReceipt)) ] $ \(key, value) ->
        reject (show key) $ invalid (KeyMap.insert key value typedFields)
  ]
  where
    reject label = assertBool label . isLeft
    parseBlock = JSON.parseEither (JSON.parseJSON @ExpectedBlock) . Object

bytes :: ByteString -> Value
bytes = toJSON . ByteStringS

hash :: W256 -> Value
hash = bytes . word256Bytes

zero, max64, emptyList :: Value
zero = String "0x00"
max64 = String "0xffffffffffffffff"
emptyList = toJSON ([] :: [Value])

header :: Header
header = Header 0 0 0 0 0 0 (logsBloom []) 0 1 100000 0 maxBound "" 0 0 7 0 0 0 0 0 Nothing

headerFields :: JSON.Object
headerFields = KeyMap.fromList
  [ ("parentHash", hash 0), ("uncleHash", hash 0), ("coinbase", bytes (word160Bytes 0))
  , ("stateRoot", hash 0), ("transactionsTrie", hash 0), ("receiptTrie", hash 0)
  , ("bloom", bytes (logsBloom [])), ("difficulty", zero), ("number", String "0x01")
  , ("gasLimit", String "0x0186a0"), ("gasUsed", zero), ("timestamp", max64)
  , ("extraData", bytes ""), ("mixHash", hash 0), ("nonce", bytes (BS.replicate 8 0))
  , ("baseFeePerGas", String "0x07"), ("withdrawalsRoot", hash 0), ("blobGasUsed", zero)
  , ("excessBlobGas", zero), ("parentBeaconBlockRoot", hash 0), ("requestsHash", hash 0)
  , ("hash", hash (headerHash header)) ]

transfer, legacy, typed :: Tx.Transaction
transfer = Tx.emptyTransaction{Tx.gasLimit = 50000, Tx.toAddr = Just 42}
legacy = Tx.sign 1 transfer{Tx.txtype = Tx.LegacyTransaction 7, Tx.v = 35}
typed = Tx.sign 1 transfer{Tx.txtype = Tx.EIP1559Transaction (Tx.FeeCaps 0 7)}

txs :: [Tx.Transaction]
txs = [legacy, typed]

legacyTx, typedTx :: JSON.Object
legacyTx = KeyMap.insert "gasPrice" (String "0x07") (signedFields legacy)
typedTx = KeyMap.fromList [("accessList", emptyList), ("maxPriorityFeePerGas", zero),
                          ("maxFeePerGas", String "0x07")] <> signedFields typed

signedFields :: Tx.Transaction -> JSON.Object
signedFields tx = KeyMap.fromList
  [ ("type", quantity (fromIntegral (Tx.txTypeByte tx.txtype))), ("chainId", String "0x01")
  , ("nonce", zero), ("gasLimit", String "0xc350"), ("to", bytes (word160Bytes 42)), ("value", zero)
  , ("data", bytes ""), ("v", quantity tx.v), ("r", quantity tx.r), ("s", quantity tx.s)
  , ("sender", toJSON (Tx.sender tx)) ]

quantity :: W256 -> Value
quantity n = if n == 0 then zero else bytes (asBE n)

legacyReceipt, typedReceipt :: ByteString
legacyReceipt = encodeReceipt 0 False 21000 []
typedReceipt = encodeReceipt 2 True 42000 events

receipts :: [ByteString]
receipts = [legacyReceipt, typedReceipt]

events :: [ConcreteLog]
events = [ConcreteLog 1 [2,3] "abc"]

legacyFields, typedFields :: JSON.Object
legacyFields = KeyMap.fromList
  [ ("type", zero), ("transactionHash", hash (keccak' (Tx.encodeTransaction legacy)))
  , ("status", Bool False), ("cumulativeGasUsed", String "0x5208"), ("bloom", bytes (logsBloom []))
  , ("logs", emptyList), ("rlp", bytes legacyReceipt) ]
typedFields = KeyMap.fromList
  [ ("type", String "0x02"), ("transactionHash", hash (keccak' (Tx.encodeTransaction typed)))
  , ("status", Bool True), ("cumulativeGasUsed", String "0xa410"), ("bloom", bytes (logsBloom events))
  , ("logs", toJSON [KeyMap.fromList [("address", bytes (word160Bytes 1)),
      ("topics", toJSON [hash 2,hash 3]), ("data", bytes "abc")]]), ("rlp", bytes typedReceipt) ]

withdrawal, block :: JSON.Object
withdrawal = KeyMap.fromList [("index", zero), ("validatorIndex", max64),
                               ("address", bytes (word160Bytes 1)), ("amount", max64)]
block = KeyMap.fromList
  [ ("blockHeader", Object headerFields), ("blocknumber", String "1"), ("uncleHeaders", emptyList)
  , ("transactions", toJSON [legacyTx, typedTx]), ("receipts", toJSON [legacyFields, typedFields])
  , ("withdrawals", toJSON [withdrawal, KeyMap.insert "index" (String "0x01") withdrawal]) ]

withdrawals :: [(Word64, Word64, Addr, Word64)]
withdrawals = [(0, maxBound, 1, maxBound), (1, maxBound, 1, maxBound)]

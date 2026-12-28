module EVM.Block.HeaderTests (tests) where

import Control.Monad (forM_)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.Blob
import EVM.Block.Header
import EVM.RLP (RLP(..), rlpdecode, rlpencode)

-- tests@v21.0.3, frontier/validation/test_header.py,
-- test_block_gas_limit_below_minimum[fork_Amsterdam-minimum-blockchain_test]
genesis, child :: Header
genesis = Header
  { parentHash = 0
  , uncleHash = 0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
  , coinbase = 0
  , stateRoot = 0x755946fd325b13b7d9bf991bc15be42800b7525fe06b56b17e44122b0fab9eaf
  , transactionsTrie = emptyRoot
  , receiptTrie = emptyRoot
  , bloom = BS.replicate 256 0
  , difficulty = 0
  , number = 0
  , gasLimit = 50000
  , gasUsed = 0
  , timestamp = 0
  , extraData = "\x00"
  , mixHash = 0
  , nonce = 0
  , baseFeePerGas = 7
  , withdrawalsRoot = emptyRoot
  , blobGasUsed = 0
  , excessBlobGas = 0
  , parentBeaconBlockRoot = 0
  , requestsHash = 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
  , extension = Just (HeaderExtension 0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347 0)
  }
  where emptyRoot = 0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421
child = genesis
  { parentHash = 0x7db0a0fff902dfd1123cee33f88f16a3accad63f6b9d4777d27bce145a70bb2b
  , coinbase = 0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba
  , stateRoot = 0xcb551c33854ae5071981f1dee750f68b13fb69b1b39aa21fdc659be0c9c78264
  , extension = Just (HeaderExtension 0x6f62fd32d23add611584549d31fda416b10d1c01106004b372d060511bfe4214 0)
  , number = 1
  , timestamp = 12
  , extraData = ""
  }

tests :: TestTree
tests = testGroup "Block header"
  [ testCase "Amsterdam fixture hashes, wire round trip and minimum gas limit" $ do
      headerHash genesis @?= child.parentHash
      headerHash child @?= 0x797b54139ec4426088e8388bc35d00780033c77d00b15a7f22cd92494048ed93
      valid child @?= Right ()
      let parent = genesis{gasLimit = 5000}
          check n = validateHeader amsterdamBlobSchedule parent child{parentHash = headerHash parent, gasLimit = n}
      check 5000 @?= Right ()
      check 4999 @?= Left InvalidGasLimit
      forM_ [genesis, child, child{nonce = maxBound, timestamp = maxBound, baseFeePerGas = maxBound}] $ \h -> do
        let encoded = encodeHeader h
        rlpdecode (rlpencode encoded) @?= Just encoded
        decodeHeader encoded @?= Right h
  , testCase "always require the slot and access list hash on executed blocks" $ do
      let parent = genesis{extension = Nothing}
      validateHeader amsterdamBlobSchedule parent child{parentHash = headerHash parent} @?= Right ()
      forM_ [1, 14999, 15000, maxBound] $ \t -> do
        valid child{timestamp = t, extension = Nothing} @?= Left InvalidHeaderFormat
        valid child{timestamp = t, extension = Just (HeaderExtension 0 maxBound)} @?= Right ()
  , testCase "strict RLP field count, shape, widths and minimal integers" $ do
      List fields <- pure $ encodeHeader child
      let malformed label = reject label . decodeHeader
          replace i item = List (take i fields <> [item] <> drop (i + 1) fields)
          bytes n = BS (BS.replicate n 1)
      malformed "not a list" (BS "")
      malformed "missing requestsHash" (List (take 20 fields))
      -- Both 22-field shapes occur in eip7843_slotnum/test_fork_transition.py.
      malformed "slot only" (List (take 21 fields <> [BS ""]))
      malformed "access list hash only" (List (take 22 fields))
      malformed "trailing field" (List (fields <> [BS ""]))
      forM_ [0..22] $ \i -> malformed ("list at " <> show i) $ replace i (List [])
      forM_ [(0,32),(1,32),(2,20),(3,32),(4,32),(5,32),(6,256),(13,32),(14,8),
             (16,32),(19,32),(20,32),(21,32)] $ \(i,n) -> do
        malformed ("short field " <> show i) $ replace i (bytes (n - 1))
        malformed ("long field " <> show i) $ replace i (bytes (n + 1))
      forM_ [7,8,9,10,11,15,17,18,22] $ \i -> do
        malformed ("zero byte " <> show i) $ replace i (BS "\x00")
        malformed ("leading zero " <> show i) $ replace i (BS "\x00\x01")
        malformed ("overflow " <> show i) $ replace i (bytes (if i `elem` [7,15] then 33 else 9))
  , testCase "parent linkage, PoS constants and extra data" $ do
      valid child{extraData = BS.replicate 32 0, mixHash = maxBound} @?= Right ()
      valid child{extraData = BS.replicate 33 0} @?= Left ExtraDataTooBig
      valid child{parentHash = 0} @?= Left InvalidParentHash
      valid child{timestamp = 0} @?= Left InvalidTimestamp
      valid child{number = 2} @?= Left InvalidBlockNumber
      let lastBlock = genesis{number = maxBound}
      validateHeader amsterdamBlobSchedule lastBlock child{parentHash = headerHash lastBlock, number = 0}
        @?= Left InvalidBlockNumber
      valid child{difficulty = 1} @?= Left InvalidDifficulty
      valid child{nonce = 1} @?= Left InvalidNonce
      valid child{uncleHash = 0} @?= Left InvalidUncleHash
      valid child{bloom = ""} @?= Left InvalidBloom
  , testCase "strict gas limit adjustment and inclusive gas use" $ do
      let check p limit used = validateHeader amsterdamBlobSchedule p
            child{parentHash = headerHash p, gasLimit = limit, gasUsed = used}
          at = check genesis{gasLimit = 10240}
      at 10231 10231 @?= Right ()
      at 10249 0 @?= Right ()
      at 10231 10232 @?= Left InvalidGasUsed
      at 10230 0 @?= Left InvalidGasLimit
      at 10250 0 @?= Left InvalidGasLimit
      check genesis{gasLimit = 0, gasUsed = 1} 5000 0 @?= Left InvalidGasLimit
      check genesis{gasLimit = maxBound} maxBound 0 @?= Right ()
  , testCase "EIP-1559 uses parent target and unbounded fee intermediates" $ do
      let check used fee expected =
            let p = genesis{gasLimit = 5001, gasUsed = used, baseFeePerGas = fee}
            in validateHeader amsterdamBlobSchedule p child{parentHash = headerHash p, gasLimit = p.gasLimit, baseFeePerGas = expected}
      check 2500 7 7 @?= Right ()
      check 2501 7 8 @?= Right ()
      check 2501 7 7 @?= Left InvalidBaseFee
      check 5000 80 90 @?= Right ()
      check 0 80 70 @?= Right ()
      check 0 maxBound (maxBound - maxBound `div` 8) @?= Right ()
      check 5000 maxBound (maxBound `div` 8 - 1) @?= Left InvalidBaseFee
  , testCase "EIP-4844 and EIP-7918 use the child schedule and parent price" $ do
      let p = genesis{baseFeePerGas = 17, blobGasUsed = gasPerBlob, excessBlobGas = 14 * gasPerBlob}
          check schedule used excess = validateHeader schedule p child
            {parentHash = headerHash p, baseFeePerGas = 15, blobGasUsed = used, excessBlobGas = excess}
          reserve = 14 * gasPerBlob + 43690
          increase = BlobSchedule 21 32 17527006
      check amsterdamBlobSchedule (21 * gasPerBlob) reserve @?= Right ()
      check increase (32 * gasPerBlob) 0 @?= Right ()
      check increase 0 reserve @?= Left IncorrectExcessBlobGas
      check amsterdamBlobSchedule 0 gasPerBlob @?= Left IncorrectExcessBlobGas
      check amsterdamBlobSchedule 1 reserve @?= Left IncorrectBlobGasUsed
      check amsterdamBlobSchedule (22 * gasPerBlob) reserve @?= Left BlobGasAboveLimit
      check amsterdamBlobSchedule maxBound reserve @?= Left BlobGasAboveLimit
      case check increase{baseFeeUpdateFraction = 0} 0 0 of
        Left (BlobCalculationError _) -> pure ()
        result -> assertFailure $ "Unexpected result for invalid schedule: " <> show result
  , testCase "EIP-7934 includes the 8 MiB boundary" $ do
      validateBlockSize 8_388_608 @?= Right ()
      reject "over limit" $ validateBlockSize 8_388_609
  ]
  where
    valid = validateHeader amsterdamBlobSchedule genesis
    reject label result = assertBool label (isLeft result)

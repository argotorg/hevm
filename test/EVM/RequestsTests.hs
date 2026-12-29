module EVM.RequestsTests (tests) where

import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.Commitments (ConcreteLog(..))
import EVM.Requests
import EVM.Types (keccak', word160Bytes, word256Bytes)

tests :: TestTree
tests = testGroup "Requests"
  [ testCase "DepositEvent matches only the emitter and first topic" $ do
      depositEventSignatureHash @?= keccak' "DepositEvent(bytes,bytes,bytes,bytes,bytes)"
      parseDepositRequests
        [ ConcreteLog 1 [depositEventSignatureHash] ""
        , ConcreteLog depositContractAddress [] ""
        , ConcreteLog depositContractAddress [1, depositEventSignatureHash] ""
        , ConcreteLog depositContractAddress [depositEventSignatureHash, 1] eventData
        ] @?= Right deposit
  , testCase "preserve log order and little-endian fields; ignore ABI padding" $ do
      let pubkey = BS.pack [1..48]
          index = BS.pack [1..8]
          modified = replace 192 pubkey (BS.take 544 eventData <> index <> BS.replicate 24 0xff)
          payload = replace 0 pubkey (replace 184 index deposit) <> deposit
      parseDepositRequests [event modified, event eventData] @?= Right payload
      executionRequests payload "" "" @?= [BS.cons 0 payload]
  , testCase "reject a matching 575 or 577 byte event even after a valid deposit" $ do
      let parse bytes = parseDepositRequests [event eventData, event bytes]
      parse (BS.take 575 eventData) @?= Left "Invalid deposit event data length"
      parse (BS.snoc eventData 0) @?= Left "Invalid deposit event data length"
  , testGroup "check all 256 bits of each layout word"
      [ testCase (name <> " " <> field) $
          parseDepositRequests [event (replace pos (BS.singleton 1) eventData)]
            @?= Left ("Invalid " <> name <> " " <> field <> " in deposit log")
      | (name, headPos, tailPos) <-
          [ ("pubkey", 0, 160), ("withdrawal credentials", 32, 256)
          , ("amount", 64, 320), ("signature", 96, 384), ("index", 128, 512)
          ]
      , (field, pos) <- [("offset", headPos), ("size", tailPos)]
      ]
  , testCase "reject swapped offsets even for identically sized fields" $ do
      let swapped = replace 64 (word256Bytes 512) (replace 128 (word256Bytes 320) eventData)
      parseDepositRequests [event swapped] @?= Left "Invalid amount offset in deposit log"
      -- As in EELS, all offsets are checked before any field size.
      parseDepositRequests [event (replace 160 (word256Bytes 0) swapped)]
        @?= Left "Invalid amount offset in deposit log"
  , testCase "empty requests commit to SHA-256 of empty bytes" $ do
      parseDepositRequests [] @?= Right ""
      executionRequests "" "" "" @?= []
      requestsHash [] @?= 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
      requestsHash (map BS.singleton [0,1,2]) @?= requestsHash []
  , testCase "opaque call results need no fixed lengths or queue limits" $ do
      let requests = executionRequests "" (BS.singleton 0) (BS.pack [4,255])
      requests @?= [BS.pack [1,0], BS.pack [2,4,255]]
      requestsHash requests @?= 0xf56b4e58a5304a862f46229064e86ce45ca754618714c755f07e05871cf910bd
      let withdrawals = BS.replicate (17 * 76) 1
          consolidations = BS.replicate (3 * 116) 2
      executionRequests "" withdrawals consolidations
        @?= [BS.cons 1 withdrawals, BS.cons 2 consolidations]
  , testCase "Osaka valid_multi_type_requests: consolidation, deposit, withdrawal from EOAs" $ do
      let withdrawal = word160Bytes 0x19c053cc13903a26dfa9c22d64724112a6fda2a4 <> zeros 56
          consolidation = word160Bytes 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff <> zeros 95 <> BS.singleton 1
          expected = 0xfa2528232472bac743b991fb82edf340c1388be210161d73808394806af47daf
      deposits <- either assertFailure pure (parseDepositRequests [event eventData])
      let requests = executionRequests deposits withdrawal consolidation
      requests @?= [BS.cons 0 deposit, BS.cons 1 withdrawal, BS.cons 2 consolidation]
      validateRequestsHash expected requests @?= Right ()
      assertBool "wrong order" (isLeft (validateRequestsHash expected (reverse requests)))
      assertBool "wrong header" (isLeft (validateRequestsHash (expected + 1) requests))
  ]

-- execution-specs tests@v21.0.3: test_valid_multi_type_requests
-- [fork_Osaka-consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa-blockchain_test].
event :: ByteString -> ConcreteLog
event = ConcreteLog 0x00000000219ab540356cbb839cbe05303d7705fa [depositEventSignatureHash]

eventData, deposit, amount :: ByteString
eventData = BS.concat
  [ BS.concat (map word256Bytes [160,256,320,384,512])
  , word256Bytes 48, zeros 64
  , word256Bytes 32, word256Bytes 1
  , word256Bytes 8, amount, zeros 24
  , word256Bytes 96, zeros 95, BS.singleton 2
  , word256Bytes 8, zeros 32
  ]
deposit = zeros 79 <> BS.singleton 1 <> amount <> zeros 95 <> BS.singleton 2 <> zeros 8
amount = BS.pack [0,0xca,0x9a,0x3b,0,0,0,0]

zeros :: Int -> ByteString
zeros n = BS.replicate n 0

replace :: Int -> ByteString -> ByteString -> ByteString
replace pos bytes original = BS.take pos original <> bytes <> BS.drop (pos + BS.length bytes) original

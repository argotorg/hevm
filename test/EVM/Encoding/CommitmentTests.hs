module EVM.Encoding.CommitmentTests (tests) where

import Data.Aeson ((.:), eitherDecodeFileStrict', parseJSON)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Object, Parser, parseEither)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import System.Environment (getEnv)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

import EVM (emptyContract, initialContract)
import EVM.Commitments
import EVM.RLP
import EVM.Test.Helpers (hex)
import EVM.Types
  ( ByteStringS(..), Contract(..), ContractCode(RuntimeCode), RuntimeCode(ConcreteRuntimeCode)
  , EType(EAddr), Expr(AbstractBuf, ConcreteBuf, ConcreteStore, Lit, LitAddr, LogEntry, Var, WAddr)
  , word256Bytes
  )

tests :: TestTree
tests = testGroup "Commitments"
  [ testCase "empty tries" $ do
      let emptyRoot = 0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421
      orderedTrieRoot [] @?= emptyRoot
      stateRoot mempty @?= Right emptyRoot
  , testCase "retain empty accounts but omit zero storage" $ do
      let root = either assertFailure pure . stateRoot . Map.singleton (LitAddr 0)
      empty <- root emptyContract
      assertBool "account must be present" (empty /= orderedTrieRoot [])
      zero <- root emptyContract { storage = ConcreteStore (Map.singleton 1 0) }
      zero @?= empty
      nonzero <- root emptyContract { storage = ConcreteStore (Map.singleton 1 1) }
      assertBool "nonzero slot" (nonzero /= empty)
  , testCase "reject unknown state" $ do
      let root = stateRoot . Map.singleton (LitAddr 1)
      assertBool "missing nonce" (isLeft (root emptyContract { nonce = Nothing }))
      assertBool "partial RPC storage" (isLeft (root emptyContract { chainStorage = True }))
      assertBool "symbolic balance" (isLeft (root emptyContract { balance = Var "amount" }))
  , testCase "Amsterdam transaction_sending_to_zero" transfer
  , indexedReceipts
  , receiptTests
  , testCase "Osaka single_small_withdrawal_root_is_hashed" $
      orderedTrieRoot [withdrawal 0 0 recipientA 100]
        @?= 0x111f82fececb123666f35bf3d6e437e5e7f992ac5db348579ca2d9f6cc7d9eec
  , testCase "Osaka withdrawal_leaf_embedding_boundary" $ do
      let root amount = orderedTrieRoot [withdrawal 0 1 recipientA amount, withdrawal 1 2 recipientB amount]
      root 0x10000 @?= 0x0e83b24d061f19b1285cf4b98cf29b4f6dc9fe8a06aacac5fe0522f6d5555386
      root 0x1000000 @?= 0x95ba3fb456a2d5a1ee25be41661c6369ab87439518ea2fe421a9a72efcdc7a6c
      root 0x100000000 @?= 0x72cc68a4692a9b6ef922a001a799b662f9bacbabfcff17ae9bb5d66c1318a64d
  , testCase "Osaka withdrawal_branch_mixes_embedded_and_hashed" $
      orderedTrieRoot
        [ withdrawal 0 0 recipientA 0x1000000
        , withdrawal 1 1 recipientB 0x10000
        , withdrawal 2 2 0x621bccc1be164ceafcc132dd24bd847f2cd8992c 0x1000000
        ] @?= 0x2a6846fe6b9ee0fe0727a2837bdcc015c2a8b9496978e7d77221679d2675a408
  ]
  where
    -- execution-specs tests@v21.0.3: tests/mpt/test_withdrawals_trie_structure.py
    recipientA = 0xc0f6dc9e5836f54caadbf59cc69346c508e1992b
    recipientB = 0x95d1be958d22adf294428c13cc71d89ff320bfd3
    withdrawal i validator addr amount = rlpList
      [rlpWord256 i, rlpWord256 validator, rlpAddrFull addr, rlpWord256 amount]

-- Read the complete post-state, including the system contracts and their
-- storage, without relying on the blockchain runner or running the VM.
transfer :: Assertion
transfer = do
  dir <- getEnv "HEVM_ETHEREUM_TESTS_REPO"
  let path = dir </> "for_amsterdam/ported_static/stTransactionTest/transaction_sending_to_zero/transaction_sending_to_zero.json"
  fixture <- either assertFailure pure =<< eitherDecodeFileStrict' path
  world <- either assertFailure pure (parseEither postState fixture)
  stateRoot world @?= Right 0x50fd068671f132d9aaa3f5559f6d7281d0d20c4119df585556c8cc9d1828b7f4
  let tx = hex $ "f860800a83032ed8940000000000000000000000000000000000000000018025"
              <> "a0cefb9301929d55fc68ddd04b5fda28d084636a24f0e9e4eda1da8d06a7fe63bf"
              <> "a0534f39dfd58b076066e7b8b7f0f1d4e8242b165ad870255526b672af396d5239"
      event = ConcreteLog 0xfffffffffffffffffffffffffffffffffffffffe
        [ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
        , 0x962aea7d0a0e077e3075514cae986ba883e67d22, 0 ] (word256Bytes 1)
  orderedTrieRoot [tx] @?= 0x66e2cc60f5707e42bd74514f7dfcdad89a2c98ac5393146af4c9c7267456ff7d
  orderedTrieRoot [encodeReceipt 0 True 0x31f38 [event]]
    @?= 0x018e200305e67761eeb8f17106be6be76d9d73809483d6ff7716ef45e8b39dfd
  where
    postState :: Object -> Parser (Map (Expr EAddr) Contract)
    postState fixture = do
      [o] <- traverse parseJSON (KeyMap.elems fixture)
      accounts <- o .: "postState"
      Map.mapKeys LitAddr <$> traverse account accounts
    account :: Object -> Parser Contract
    account obj = do
      ByteStringS code <- obj .: "code"
      nonce <- obj .: "nonce"
      balance <- obj .: "balance"
      storage <- obj .: "storage"
      pure (initialContract (RuntimeCode (ConcreteRuntimeCode code)))
        { nonce = Just nonce, balance = Lit balance, storage = ConcreteStore storage }

-- The index keys grow at 128 and 256. The vectors include both odd and
-- even extension paths and branches with empty-path leaves.
indexedReceipts :: TestTree
indexedReceipts = testGroup "Osaka index_trie_shapes"
  [ testCase ("txs_" <> show n) $
      orderedTrieRoot [encodeReceipt 0 True (21000 * i) [] | i <- [1..n]] @?= expected
  | (n, expected) <-
      [ (17,  0xd3aea88a6bd0ea6ea4a5d024ef610cf722474e7719ce2397e5285c68e6221d0f)
      , (129, 0xe85fe9172e4db0df82865ac055bad84ce48bc90d0bc095632676277b1ebed0a7)
      , (130, 0xcd04375e5321aae8c188ebaaf8806acf92c85ef34b8e159c87da2d6cb17de9f3)
      , (145, 0x4888c55f7b3d63a4e304e3808a4664c58b5950cefbfe918cc9bab8249f54cbda)
      , (257, 0x45a8ea702972bf053785b3e2943feec7a4c7fb07507fb49a203aa5bd1e41a341)
      , (258, 0xf0ebd796b353b702be220e1c905930603c160547f68ccd3fa19deb155a3fd1ab)
      , (273, 0x00cb49214e9564beef671fdaf0ac7cd71315a3a10c53060aeb9b3834ca8ef6da)
      ]
  ]

receiptTests :: TestTree
receiptTests = testGroup "Receipts"
  [ testCase "Osaka set_code_to_log LOG3" $ do
      let addr = 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff
          bytes = word256Bytes 0x1234
          event = ConcreteLog addr [1,2,3] bytes
          bloom = logsBloom [event]
      concreteLog (LogEntry (WAddr (LitAddr addr)) (ConcreteBuf bytes) (map Lit [1,2,3])) @?= Right event
      BS.length bloom @?= 256
      filter ((/= 0) . snd) (zip [0 :: Int ..] (BS.unpack bloom)) @?=
        [(0,4), (52,0x12), (61,4), (85,4), (107,1), (170,1), (181,0x80), (190,0x40), (220,1), (222,0x40), (245,0x80)]
      orderedTrieRoot [encodeReceipt 4 True 0x9553 [event]]
        @?= 0x81deb5b968c9fe77341af2a641a9e1ab004e0915439f1cdb483e96d81429880d
  , testCase "Osaka vmLogTest logTwice in chronological order" $ do
      let event = ConcreteLog 0xcccccccccccccccccccccccccccccccccccccccc []
          a = event (hex "aabbffffffffffffffffffffffffffffffffffffffffffffffffffffffffccdd")
          b = event (BS.replicate 16 0xff)
      logsBloom [a, b] @?= logsBloom [a]
      orderedTrieRoot [encodeReceipt 0 True 0x752a [a, b]]
        @?= 0xe7cd2720d044055ca2f4e15cdf7afee90bf12b38ba675f1916d8d4946a486cce
  , testCase "Osaka point_evaluation tx_entry_point insufficient_gas" $
      orderedTrieRoot [encodeReceipt 1 False 0x16fc3 []]
        @?= 0x2025e31497efabae9ff1ed0f93e9fb04819d22b8f96d8f53bc7eeae409a5d34d
  , testCase "type prefix, failed status and maximum cumulative gas" $ do
      logsBloom [] @?= BS.replicate 256 0
      encodeReceipt 3 False maxBound [] @?=
        hex "03f9010e8088ffffffffffffffffb90100" <> BS.replicate 256 0 <> hex "c0"
  , testCase "log conversion rejects nonconcrete fields and invalid emitters" $ do
      let event a d ts = concreteLog (LogEntry a d ts)
      event (Lit 1) (ConcreteBuf "") [] @?= Right (ConcreteLog 1 [] "")
      assertBool "address overflow" (isLeft (event (Lit maxBound) (ConcreteBuf "") []))
      assertBool "address" (isLeft (event (Var "addr") (ConcreteBuf "") []))
      assertBool "data" (isLeft (event (Lit 1) (AbstractBuf "data") []))
      assertBool "topic" (isLeft (event (Lit 1) (ConcreteBuf "") [Var "topic"]))
  ]

module EVM.Encoding.CommitmentTests (tests) where

import Data.Aeson ((.:), eitherDecodeFileStrict', parseJSON)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Object, Parser, parseEither)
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
  , EType(EAddr), Expr(ConcreteStore, Lit, LitAddr, Var)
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
  , testCase "Osaka transaction_sending_to_zero" transfer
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
  let path = dir </> "for_osaka/ported_static/stTransactionTest/transaction_sending_to_zero/transaction_sending_to_zero.json"
  fixture <- either assertFailure pure =<< eitherDecodeFileStrict' path
  world <- either assertFailure pure (parseEither postState fixture)
  stateRoot world @?= Right 0x415c96ed5bb0003dc282824486886fd53acaf277686ea26200055285a2cff1bc
  let tx = hex $ "f85f800a8261a8940000000000000000000000000000000000000000018026"
              <> "a02d4fc79a7643488cfa978149494f21cfa0ea50d2bd9814a2e78088aa23b8df42"
              <> "a07399e156c6aec793ecf205efe0460e843dbbce45f93530faeda247ead212f91e"
  orderedTrieRoot [tx] @?= 0x90138cdb90e8b9ca0df676b8e4d6e15d9d0ea87648833ab403caa3ea7e45ec07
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

module EVM.BlockAccessListTests (tests) where

import Data.Aeson ((.:), eitherDecodeFileStrict', parseJSON)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Object, Parser, parseEither)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Word (Word64)
import System.Environment (getEnv)
import System.FilePath ((</>))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit

import EVM (emptyContract, initialContract)
import EVM.BlockAccessList qualified as BAL
import EVM.Requests (beaconRootsAddress, historyStorageAddress, withdrawalRequestAddress, consolidationRequestAddress)
import EVM.RLP (RLP(..), decodeRLP)
import EVM.Test.Helpers (hex)
import EVM.Types
  ( Addr, ByteStringS(..), Contract(..), ContractCode(InitCode, RuntimeCode), EType(EAddr)
  , Expr(ConcreteBuf, ConcreteStore, Lit, LitAddr, SymAddr, Var), RuntimeCode(ConcreteRuntimeCode), W256
  )

type World = Map (Expr EAddr) Contract

record :: Word64 -> World -> World -> [Addr] -> [(Addr, W256)] -> BAL.Builder -> IO BAL.Builder
record index before after addresses slots = either assertFailure pure .
  BAL.recordIndex index before after (Set.fromList (map LitAddr addresses))
    (Set.fromList [(LitAddr a, key) | (a, key) <- slots])

runtime :: ByteString -> Contract
runtime = initialContract . RuntimeCode . ConcreteRuntimeCode

changes :: [(ByteString, ByteString)] -> RLP
changes entries = List [List [BS i, BS v] | (i, v) <- entries]

tests :: TestTree
tests = testGroup "BlockAccessList"
  [ testCase "EIP-7928 empty list" $ do
      BAL.encode BAL.empty @?= hex "c0"
      BAL.root BAL.empty @?= 0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
      BAL.withinLimit 0 BAL.empty @?= True
  , testCase "reverted and ephemeral accesses survive, untouched state stays out" $ do
      let unused = Map.singleton (LitAddr 42) emptyContract
          after = Map.singleton (LitAddr 42) emptyContract
            { tStorage = ConcreteStore (Map.singleton 0 1), origStorage = ConcreteStore (Map.singleton 1 2) }
      b <- record 1 unused after [256, 0] [(256, 0)] BAL.empty
      c <- record 2 after after [0] [(256, 0), (1, 0), (1, 100)] b
      decodeRLP (BAL.encode c) @?= Right (List
        [ List [BS (BS.replicate 20 0), List [], List [], List [], List [], List []]
        , List [BS (BS.replicate 19 0 <> "\x01"), List [], List [BS "", BS "\x64"], List [], List [], List []]
        , List [BS (BS.replicate 18 0 <> "\x01\x00"), List [], List [BS ""], List [], List [], List []]
        ])
      BAL.itemCount c @?= 6
      BAL.withinLimit 11999 c @?= False
      BAL.withinLimit 12000 c @?= True
  , testCase "reads promote across indices; no-op writes never erase changes" $ do
      let world slots = Map.singleton (LitAddr 1) (runtime "\x00")
            { storage = ConcreteStore (Map.fromList slots) }
          before = world [(0,42), (2,2), (3,3)]
          start = world [(2,2), (3,3)]
          middle = world [(0,0), (1,128), (2,2), (3,0)]
          end = world [(0,42), (2,2)]
      a <- record 0 before start [] [(1,1), (1,256), (1,255)] BAL.empty
      b <- record 1 start middle [] [(1,2), (1,3)] a
      c <- record 2 middle middle [] [(1,0), (1,1), (1,2)] b
      d <- record 3 middle end [] [] c
      BAL.itemCount d @?= 7
      decodeRLP (BAL.encode d) @?= Right (List [List
        [ BS (BS.replicate 19 0 <> "\x01")
        , List [ List [BS "", changes [("", ""), ("\x03", "\x2a")]]
               , List [BS "\x01", changes [("\x01", "\x80"), ("\x03", "")]]
               , List [BS "\x03", changes [("\x01", "")]] ]
        , List [BS "\x02", BS "\xff", BS "\x01\x00"]
        , List [], List [], List [] ]])
  , testCase "creation wipes storage without writing its untouched slots" $ do
      let world = Map.singleton (LitAddr 0)
          pre = emptyContract { storage = ConcreteStore (Map.fromList [(1,1), (2,2)]) }
          post = emptyContract { nonce = Just 1, storage = ConcreteStore (Map.singleton 0 1) }
      b <- record 1 (world pre) (world post) [] [(0,1)] BAL.empty
      decodeRLP (BAL.encode b) @?= Right (List [List
        [ BS (BS.replicate 20 0), List [List [BS "", changes [("\x01", "\x01")]]]
        , List [BS "\x01"], List [], changes [("\x01", "\x01")], List [] ]])
  , testCase "sparse slot clear versus whole-account deletion" $ do
      let world = Map.singleton (LitAddr 0)
          account = emptyContract { balance = Lit 1 }
          pre = world account { storage = ConcreteStore (Map.singleton 1 42) }
          address = BS (BS.replicate 20 0)
      cleared <- record 1 pre (world account) [] [] BAL.empty
      deleted <- record 1 pre mempty [] [] BAL.empty
      decodeRLP (BAL.encode cleared) @?= Right (List [List
        [ address, List [List [BS "\x01", changes [("\x01", "")]]]
        , List [], List [], List [], List [] ]])
      decodeRLP (BAL.encode deleted) @?= Right (List [List
        [ address, List [], List [], changes [("\x01", "")], List [], List [] ]])
  , testCase "balance, nonce and designation ordered numerically, including clears" $ do
      let world = Map.singleton (LitAddr 0)
          code = hex "ef0100" <> BS.replicate 20 1
          funded = world emptyContract { balance = Lit 1 }
          delegated = world (runtime code) { nonce = Just maxBound, balance = Lit maxBound }
          cleared = world emptyContract
      a <- record 256 delegated cleared [] [] BAL.empty
      b <- record 255 funded delegated [] [] a
      c <- record 1 mempty funded [] [] b
      d <- record 0xffffffff cleared mempty [] [] c
      let zeroed = ("\x01\x00", "")
      decodeRLP (BAL.encode d) @?= Right (List [List
        [ BS (BS.replicate 20 0), List [], List []
        , changes [("\x01", "\x01"), ("\xff", BS.replicate 32 255), zeroed]
        , changes [("\xff", BS.replicate 8 255), zeroed]
        , changes [("\xff", code), zeroed] ]])
  , testCase "reject oversized indices and non-concrete inputs" $ do
      let bad i w a s = isLeft (BAL.recordIndex i mempty w a s BAL.empty)
          invalid c = bad 1 (Map.singleton (LitAddr 1) c) mempty mempty
      assertBool "index overflow" (bad 0x100000000 mempty mempty mempty)
      assertBool "account access" (bad 1 mempty (Set.singleton (SymAddr "a")) mempty)
      assertBool "slot access" (bad 1 mempty mempty (Set.singleton (SymAddr "a", 1)))
      assertBool "nonce" (invalid emptyContract { nonce = Nothing })
      assertBool "balance" (invalid emptyContract { balance = Var "amount" })
      assertBool "code" (invalid emptyContract { code = InitCode "" (ConcreteBuf "") })
      assertBool "partial storage" (invalid emptyContract { chainStorage = True })
  , vector "eip_mainnet/bal_contract_creation_mainnet" [] id
  , vector "eip_mainnet/bal_storage_and_value_mainnet"
      [(0x3dcf5c737d083ff527796cb59bea684504c71599, 2)] id
  , vector "block_access_lists_cross_index/bal_withdrawal_contract_cross_index"
      [(withdrawalRequestAddress, 6)] enqueue
  ]

-- tests@v21.0.3: each vector has one transaction. Take the two pre-call
-- results from postState and reconstruct any intermediate queue state.
-- The expected commitment comes from the header, not the JSON access list.
vector :: FilePath -> [(Addr, W256)] -> (World -> World) -> TestTree
vector name txReads afterTx = testCase name $ do
  dir <- getEnv "HEVM_ETHEREUM_TESTS_REPO"
  let path = dir </> "for_amsterdam/amsterdam/eip7928_block_level_access_lists" </> name <> ".json"
  fixture <- either assertFailure pure =<< eitherDecodeFileStrict' path
  (pre, post, timestamp, expected) <- either assertFailure pure (parseEither inputs fixture)
  let preCalls = Set.fromList (map LitAddr [historyStorageAddress, beaconRootsAddress])
      start = Map.restrictKeys post preCalls <> pre
      end = afterTx post
      queues = [withdrawalRequestAddress, consolidationRequestAddress,
                0x000064d678505ad48f8ccb093bc65613800e8282, 0x0000bff46984e3725691fa540a8c7589300d8282]
  a <- record 0 pre start [] [(beaconRootsAddress, timestamp `mod` 8191 + 8191)] BAL.empty
  b <- record 1 start end [] txReads a
  c <- record 2 end post [] [(addr, k) | addr <- queues, k <- [0..3]] b
  BAL.root c @?= expected
  where
    inputs :: Object -> Parser (World, World, W256, W256)
    inputs fixture = do
      [o] <- traverse parseJSON (KeyMap.elems fixture)
      [block] <- o .: "blocks"
      header <- block .: "blockHeader"
      let world field = Map.mapKeys LitAddr <$> (o .: field >>= traverse account)
      (,,,) <$> world "pre" <*> world "postState" <*> header .: "timestamp" <*> header .: "blockAccessListHash"
    account :: Object -> Parser Contract
    account obj = do
      ByteStringS code <- obj .: "code"
      nonce <- obj .: "nonce"
      balance <- obj .: "balance"
      storage <- obj .: "storage"
      pure (runtime code) { nonce = Just nonce, balance = Lit balance, storage = ConcreteStore storage }

-- Count and tail are both one immediately before the post-execution sweep.
enqueue :: World -> World
enqueue = Map.adjust pending (LitAddr withdrawalRequestAddress)
  where
    pending c = c { storage = case c.storage of
      ConcreteStore slots -> ConcreteStore (Map.insert 1 1 (Map.insert 3 1 slots))
      other -> other } :: Contract

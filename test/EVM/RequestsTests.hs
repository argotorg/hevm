module EVM.RequestsTests (tests) where

import Control.Monad (forM_)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Data.List (sort, subsequences)
import Data.Map.Strict qualified as Map
import Test.Tasty
import Test.Tasty.HUnit

import EVM (initialContract)
import EVM.Blob (amsterdamBlobSchedule)
import EVM.Block qualified as Block
import EVM.Block.Header qualified as Header
import EVM.Commitments (ConcreteLog(..), orderedTrieRoot, stateRoot)
import EVM.Effects (runApp)
import EVM.RLP (RLP(List), rlpAddrFull, rlpList)
import EVM.Requests
import EVM.Types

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
      executionRequests payload "" "" "" "" @?= [BS.cons 0 payload]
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
      executionRequests "" "" "" "" "" @?= []
      requestsHash [] @?= 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
      requestsHash (map BS.singleton [0..4]) @?= requestsHash []
  , testCase "each subset retains its original tags; bare tags never affect the hash" $
      forM_ (subsequences [0..4]) $ \tags -> do
        let payload t = if t `elem` tags then BS.pack [t,0] else ""
            requests = executionRequests (payload 0) (payload 1) (payload 2) (payload 3) (payload 4)
        requests @?= [BS.pack [t,t,0] | t <- tags]
        requestsHash requests @?= requestsHash [BS.cons t (payload t) | t <- [0..4]]
  , testCase "opaque call results need no fixed lengths or queue limits" $ do
      let requests = executionRequests "" (BS.singleton 0) (BS.pack [4,255]) "" ""
      requests @?= [BS.pack [1,0], BS.pack [2,4,255]]
      requestsHash requests @?= 0xf56b4e58a5304a862f46229064e86ce45ca754618714c755f07e05871cf910bd
      let withdrawals = BS.replicate (17 * 76) 1
          consolidations = BS.replicate (3 * 116) 2
      executionRequests "" withdrawals consolidations "" ""
        @?= [BS.cons 1 withdrawals, BS.cons 2 consolidations]
  -- tests@v21.0.3, Amsterdam test_modified_builder_contract.py:
  -- test_extra_builder_deposits/exits[max_plus_1_builder_*_requests].
  , testCase "the contracts, not the EL, cap builder record counts" $ do
      let builderDeposits = BS.concat
            [ zeros 47 <> BS.singleton i <> word256Bytes 2 <> amount <> zeros 95 <> BS.singleton 3
            | i <- [1..65] ]
          builderExits = BS.concat [zeros 67 <> BS.singleton i | i <- [1..17]]
          ds = executionRequests "" "" "" builderDeposits ""
          es = executionRequests "" "" "" "" builderExits
      ds @?= [BS.cons 3 builderDeposits]
      es @?= [BS.cons 4 builderExits]
      requestsHash ds @?= 0x9d10b01a0012c7a3e023f72e83d63c2d048fffeabef4ab30d902d98f1c40e761
      requestsHash es @?= 0x5559ac4a66f91de55eb035240f4effdd68a683db8f2684748344ac4db733ecfe
  , testCase "0xb0 validator credentials do not reroute deposits to builders" $ do
      let credentials = BS.singleton 0xb0
      payload <- either assertFailure pure $ parseDepositRequests
        [ event (replace 288 credentials eventData)
        , ConcreteLog builderDepositContractAddress [depositEventSignatureHash] ""
        ]
      executionRequests payload "" "" "" "" @?= [BS.cons 0 (replace 48 credentials deposit)]
  , testCase "Amsterdam valid_multi_type_requests: all five types from EOAs" $ do
      let withdrawal = word160Bytes 0x19c053cc13903a26dfa9c22d64724112a6fda2a4 <> zeros 56
          consolidation = word160Bytes 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff <> zeros 95 <> BS.singleton 1
          builderDeposit = BS.take 184 deposit -- same fields here, but no validator index
          builderExit = word160Bytes 0xc9b9a62963aa4aaef854f05195c12fb419cda45f <> zeros 48
          expected = 0x2aa77aedc728210543ee2a7742206f985b4391ad6c341bf1de82ac6775860e61
      deposits <- either assertFailure pure (parseDepositRequests [event eventData])
      let validators = executionRequests deposits withdrawal consolidation "" ""
          requests = executionRequests deposits withdrawal consolidation builderDeposit builderExit
      validators @?= [BS.cons 0 deposit, BS.cons 1 withdrawal, BS.cons 2 consolidation]
      requestsHash validators @?= 0xfa2528232472bac743b991fb82edf340c1388be210161d73808394806af47daf
      requests @?= validators <> [BS.cons 3 builderDeposit, BS.cons 4 builderExit]
      assertBool "missing builders" (isLeft (validateRequestsHash expected validators))
      validateRequestsHash expected requests @?= Right ()
      assertBool "wrong order" (isLeft (validateRequestsHash expected (reverse requests)))
      assertBool "wrong header" (isLeft (validateRequestsHash (expected + 1) requests))
  , systemCalls
  ]

-- Run actual calls in an empty block, without a factory or validator deposit
-- contract. Each checked target logs and returns a distinct one-byte record.
systemCalls :: TestTree
systemCalls = testGroup "checked system calls"
  [ testCase "commit opaque output, not system logs, receipts or gas" $ do
      result <- run world >>= either (assertFailure . show) pure
      result.requests @?= expected
      result.receipts @?= []
      result.blockAccessList @?= bal
      Map.keys result.chain.accounts @?= Map.keys world
  , testCase "empty allocations survive unrelated execution and zero-value reads" $ do
      forM_ [LitAddr 42, LitAddr beaconRootsAddress] $ \addr -> do
        let allocated = Map.insert addr (contract "") world
        result <- run allocated >>= either (assertFailure . show) pure
        Map.keys result.chain.accounts @?= Map.keys allocated
  , testCase "header commitment is mandatory without a sidecar" $ do
      result <- apply world Nothing 0
      case result of
        Left (Block.BadAccessListHash 0 actual) -> actual @?= keccak' bal
        _ -> assertFailure "did not check the computed access-list commitment"
  , testCase "checked access list includes both unchecked system targets" $ do
      let missing = rlpList []
      result <- apply world (Just missing) (keccak' missing)
      case result of
        Left (Block.BadAccessList supplied actual) -> do
          supplied @?= keccak' missing
          actual @?= keccak' bal
        _ -> assertFailure "used the sidecar in place of the computed list"
  , testCase "no injected code, even on an otherwise empty block" $
      forM_ targets $ \addr -> run (Map.delete (LitAddr addr) world) >>= \case
        Left (Block.MissingSystemCode missing) -> missing @?= addr
        _ -> assertFailure ("expected missing code at " <> show addr)
  , testCase "revert invalidates before checking later targets" $
      forM_ targets $ \addr -> do
        let earlier = takeWhile (/= addr) targets
            accounts = Map.filterWithKey (\a _ -> a `elem` map LitAddr earlier) world
        run (Map.insert (LitAddr addr) (contract "\x5f\x5f\xfd") accounts) >>= \case
          Left (Block.SystemCallFailed failed (Revert out)) -> (failed, out) @?= (addr, ConcreteBuf "")
          _ -> assertFailure ("expected revert at " <> show addr)
  ]
  where
    targets = [ withdrawalRequestAddress, consolidationRequestAddress
              , 0x0000bff46984e3725691fa540a8c7589300d8282, 0x000064d678505ad48f8ccb093bc65613800e8282 ]
    contract = initialContract . RuntimeCode . ConcreteRuntimeCode
    world = Map.fromList
      [ (LitAddr addr, contract (BS.pack [0x60,i,0x5f,0x53,0x60,1,0x5f,0xa0,0x60,1,0x5f,0xf3]))
      | (addr, i) <- zip targets [1..] ]
    expected = [BS.pack [i,i] | i <- [1..4]]
    emptyRoot = orderedTrieRoot []
    -- Only six account reads, including the two unchecked targets.
    bal = rlpList [List (rlpAddrFull addr : replicate 5 (List []))
                  | addr <- sort (beaconRootsAddress : historyStorageAddress : targets)]
    run accounts = apply accounts (Just bal) (keccak' bal)
    apply accounts supplied hash = do
      root <- either assertFailure pure (stateRoot accounts)
      let parent = Header.Header
            { Header.parentHash = 0, Header.uncleHash = keccak' (rlpList []), Header.coinbase = 0
            , Header.stateRoot = root, Header.transactionsTrie = emptyRoot, Header.receiptTrie = emptyRoot
            , Header.bloom = zeros 256, Header.difficulty = 0, Header.number = 0
            , Header.gasLimit = 50000, Header.gasUsed = 0, Header.timestamp = 0
            , Header.extraData = "", Header.mixHash = 0, Header.nonce = 0, Header.baseFeePerGas = 7
            , Header.withdrawalsRoot = emptyRoot, Header.blobGasUsed = 0, Header.excessBlobGas = 0
            , Header.parentBeaconBlockRoot = 0, Header.requestsHash = requestsHash []
            , Header.extension = Just (Header.HeaderExtension (keccak' (rlpList [])) 0) }
          child = parent { Header.parentHash = Header.headerHash parent, Header.number = 1, Header.timestamp = 12
                         , Header.requestsHash = requestsHash expected
                         , Header.extension = Just (Header.HeaderExtension hash 1) }
      runApp $ Block.applyBlock amsterdamBlobSchedule (Block.genesis 1 parent accounts)
        (Block.ExecutionBlock child [] [] supplied)

-- execution-specs tests@v21.0.3: test_valid_multi_type_requests
-- [fork_Amsterdam-consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa+
-- builderdeposit_from_eoa+builderexit_from_eoa-blockchain_test].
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

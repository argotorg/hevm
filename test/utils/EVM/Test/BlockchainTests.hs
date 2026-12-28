{-|
Module      : EVM.Test.BlockchainTests
Description : Running the ethereum/tests blockchain tests

Discover cases from the independent index generated during fixture extraction.
Keep the large JSON files alive only while their tests are running.
-}
module EVM.Test.BlockchainTests (prepareTests, allTestCases) where

import Control.Monad (foldM, forM_, unless)
import Control.Monad.IO.Class (liftIO)
import Data.Aeson ((.:), (.:?), FromJSON (..))
import Data.Aeson qualified as JSON
import Data.Aeson.Types qualified as JSON
import Data.ByteString (ByteString)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Word (Word64)
import System.Environment (getEnv)
import System.FilePath ((</>), takeDirectory)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.Runners (testsNames)

import EVM (initialContract)
import EVM.Blob qualified as Blob
import EVM.Block
import EVM.Block.Header
import EVM.Commitments (stateRoot)
import EVM.Effects (App, runApp)
import EVM.RLP (RLP(..), decodeRLP, decodeRLPInteger)
import EVM.Test.BlockExpectations
import EVM.Transaction (TxError(..), fixedBytes, quantity)
import EVM.Types hiding (Case)

data Case = Case
  { network :: Text
  , chainId :: W256
  , blobSchedules :: Map Text Blob.BlobSchedule
  , firstHeader :: Header
  , genesisRLP :: ByteString
  , pre :: World
  , blocks :: [FixtureBlock]
  , lastHash :: W256
  , post :: World
  }

data FixtureBlock = FixtureBlock ByteString (Maybe ByteString) (Either Text ExpectedBlock)

instance FromJSON FixtureBlock where
  parseJSON = JSON.withObject "block" $ \obj -> do
    ByteStringS bytes <- obj .: "rlp"
    (sidecar, expected) <- obj .:? "expectException" >>= \case
      Just reason -> do
        -- Invalid RLP cases may lack a decoded object altogether. If
        -- present, take only the sidecar, never a decoded block field.
        sidecar <- traverse parseAccessList =<< obj .:? "rlp_decoded"
        pure (sidecar, Left reason)
      Nothing -> (,) <$> (Just <$> parseAccessList obj) <*> (Right <$> parseJSON (JSON.Object obj))
    pure (FixtureBlock bytes sidecar expected)

instance FromJSON Case where
  parseJSON = JSON.withObject "blockchain case" $ \obj -> do
    config <- obj .: "config"
    ByteStringS genesisRLP <- obj .: "genesisRLP"
    Case <$> obj .: "network"
         <*> (config .: "chainid" >>= quantity)
         <*> (config .: "blobSchedule" >>= traverse parseSchedule)
         <*> (obj .: "genesisBlockHeader" >>= parseHeader)
         <*> pure genesisRLP
         <*> (obj .: "pre" >>= parseWorld)
         <*> obj .: "blocks"
         <*> (obj .: "lastblockhash" >>= fixedBytes 32)
         <*> (obj .: "postState" >>= parseWorld)
    where
      parseSchedule s = Blob.BlobSchedule
        <$> (s .: "target" >>= quantity)
        <*> (s .: "max" >>= quantity)
        <*> (s .: "baseFeeUpdateFraction" >>= quantity)

-- Use the same checked conversions for account fields as for transactions.
-- Zero-valued slots are not present in Ethereum's storage trie.
parseWorld :: Map Text JSON.Object -> JSON.Parser World
parseWorld = fmap Map.fromList . traverse account . Map.toList
  where
    account (key, obj) = do
      addr <- LitAddr . fromIntegral <$> fixedBytes 20 (JSON.String key)
      ByteStringS code <- obj .: "code"
      nonce <- obj .: "nonce" >>= quantity
      balance <- obj .: "balance" >>= quantity
      slots <- obj .: "storage" >>= traverse slot . Map.toList
      let storage = ConcreteStore $ Map.filter (/= 0) (Map.fromList slots)
          c = initialContract (RuntimeCode (ConcreteRuntimeCode code))
      pure (addr, c { nonce = Just nonce, balance = Lit balance, storage, origStorage = storage } :: Contract)
    slot (key, value) = (,) <$> quantity (JSON.String key) <*> quantity value

-- Counts of complete cases that run entirely under Amsterdam.
transition :: Text
transition = "BPO2ToAmsterdamAtTime15k"

expectedCounts :: Map Text Int
expectedCounts = Map.fromList
  [ (transition, 15)
  , ("Amsterdam", 26417)
  -- The upstream loader runs these scenarios with Amsterdam rules
  -- and a different blob schedule, not a later execution fork.
  , ("AmsterdamBPODecrease", 190)
  , ("AmsterdamBPOIncrease", 190)
  , ("AmsterdamToBPODecreaseAtTime15k", 24)
  , ("AmsterdamToBPOIncreaseAtTime15k", 26)
  ]

type CaseIndex = Map FilePath (Map Text Text)

readFixture :: FromJSON a => FilePath -> IO a
readFixture path = JSON.eitherDecodeFileStrict' path >>= either
  (\err -> fail $ path <> ": " <> err) pure

-- A transition genesis may be an older parent; it is never executed.
-- Select on wire timestamps, not expected acceptance or execution results.
-- Never truncate a multi-block case or silently discard undecodable input.
selectCases :: FilePath -> FilePath -> Map Text Text -> IO (Map Text Text)
selectCases root path names
  | transition `notElem` Map.elems names = pure candidates
  | otherwise = do
      raw <- readFixture (root </> path)
      let eligible name fork
            | fork /= transition = pure True
            | otherwise = do
                value <- maybe (fail "Missing transition case") pure (Map.lookup name raw)
                case JSON.parseEither timestamps value of
                  Left err -> fail $ path <> ": " <> Text.unpack name <> ": " <> err
                  Right times -> pure (all (>= 15000) times)
      keep <- Map.traverseWithKey eligible candidates
      pure $ Map.intersection candidates (Map.filter id keep)
  where
    candidates = Map.filter (`Map.member` expectedCounts) names
    timestamps = JSON.withObject "transition case" $ \obj -> do
      blocks <- obj .: "blocks"
      traverse timestamp (blocks :: [JSON.Object])
    timestamp block = do
      ByteStringS bytes <- block .: "rlp"
      either fail pure $ decodeRLP bytes >>= \case
        List (List fields : _) | t : _ <- drop 11 fields -> decodeRLPInteger "timestamp" 8 t
        _ -> Left "Malformed transition header"

readIndex :: IO (FilePath, CaseIndex)
readIndex = do
  root <- getEnv "HEVM_ETHEREUM_TESTS_REPO"
  index <- readFixture (takeDirectory root </> "cases.json")
  let transitions = length [() | names <- Map.elems index, fork <- Map.elems names, fork == transition]
  unless (transitions == 193) $ fail $ "Unexpected transition case count: " <> show transitions
  selected <- Map.filter (not . Map.null) <$> Map.traverseWithKey (selectCases root) index
  let counts = Map.fromListWith (+)
        [ (fork, 1) | names <- Map.elems selected, fork <- Map.elems names ]
  forM_ (Map.toList counts) $ \(fork, n) ->
    putStrLn $ Text.unpack fork <> ": " <> show n <> " blockchain tests"
  unless (counts == expectedCounts) $
    fail $ "Unexpected fixture counts: " <> show counts <> "; expected " <> show expectedCounts
  enabled <- enabledCases selected
  pure (root, enabled)

-- Temporary exclusions for unsupported fixture groups. Match a path
-- prefix for a whole group, or parameters within a mixed file. Check
-- discovery before exclusions, and report the number left out.
enabledCases :: CaseIndex -> IO CaseIndex
enabledCases index = do
  let keep path names
        | any (`Text.isPrefixOf` Text.pack path) pending = Map.empty
        | otherwise = case Map.lookup path pendingVariants of
            Nothing -> names
            Just parts -> Map.filterWithKey (\name _ -> not (any (`Text.isInfixOf` name) parts)) names
      enabled = Map.filter (not . Map.null) (Map.mapWithKey keep index)
      count = sum . map Map.size . Map.elems
      skipped = count index - count enabled
  putStrLn $ show skipped <> " temporarily disabled blockchain tests"
  unless (skipped == 2019) $ fail "Unexpected temporary exclusions"
  pure enabled
  where
    pending :: [Text]
    pending =
      [ "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/call_opcode_types.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/external_vectors.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/invalid_inputs.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/valid_inputs.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile_gas/"
      , "for_amsterdam/osaka/eip7951_p256verify_precompiles/"
      , "for_amsterdam/ported_static/stSpecialTest/failed_tx_xcf416c53_paris/"
      , "for_amsterdam/prague/eip2537_bls_12_381_precompiles/"
      ]
    pendingVariants :: Map FilePath [Text]
    pendingVariants = Map.fromList
      [ ("for_amsterdam/amsterdam/eip2780_reduce_intrinsic_tx_gas/value_moving_transactions/value_move_to_precompiles.json",
        [ "precompile_0x000000000000000000000000000000000000000a"
        , "precompile_0x000000000000000000000000000000000000000b"
        , "precompile_0x000000000000000000000000000000000000000c"
        , "precompile_0x000000000000000000000000000000000000000d"
        , "precompile_0x000000000000000000000000000000000000000e"
        , "precompile_0x000000000000000000000000000000000000000f"
        , "precompile_0x0000000000000000000000000000000000000010"
        , "precompile_0x0000000000000000000000000000000000000011"
        , "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists/bal_precompile_call_opcode.json",
        [ "precompile_0x000000000000000000000000000000000000000a"
        , "precompile_0x000000000000000000000000000000000000000b"
        , "precompile_0x000000000000000000000000000000000000000c"
        , "precompile_0x000000000000000000000000000000000000000d"
        , "precompile_0x000000000000000000000000000000000000000e"
        , "precompile_0x000000000000000000000000000000000000000f"
        , "precompile_0x0000000000000000000000000000000000000010"
        , "precompile_0x0000000000000000000000000000000000000011"
        , "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists/bal_precompile_funded.json",
        [ "precompile_0x000000000000000000000000000000000000000a"
        , "precompile_0x000000000000000000000000000000000000000b"
        , "precompile_0x000000000000000000000000000000000000000c"
        , "precompile_0x000000000000000000000000000000000000000d"
        , "precompile_0x000000000000000000000000000000000000000e"
        , "precompile_0x000000000000000000000000000000000000000f"
        , "precompile_0x0000000000000000000000000000000000000010"
        , "precompile_0x0000000000000000000000000000000000000011"
        , "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_invalid/bal_invalid_missing_account.json",
        [ "scenario_precompile" ])
      , ("for_amsterdam/berlin/eip2929_gas_cost_increases/call/call_precompile_range_boundaries.json",
        [ "address_0x0000000000000000000000000000000000000011"
        , "address_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/byzantium/eip214_staticcall/staticcall/staticcall_call_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-zero_value" ])
      , ("for_amsterdam/byzantium/eip214_staticcall/staticcall/staticcall_call_to_precompile_from_contract_init.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-create_opcode_CREATE-zero_value"
        , "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-create_opcode_CREATE2-zero_value" ])
      , ("for_amsterdam/byzantium/eip214_staticcall/staticcall/staticcall_nested_call_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-zero_value" ])
      , ("for_amsterdam/byzantium/eip214_staticcall/staticcall/staticcall_reentrant_call_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-zero_value" ])
      , ("for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/tx_entry_point.json",
        [ "-correct_proof-exact_gas]", "-correct_proof-extra_gas]" ])
      , ("for_amsterdam/frontier/precompiles/precompiles/precompile_as_coinbase.json",
        [ "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/frontier/precompiles/precompiles/precompiles.json",
        [ "address_0x000000000000000000000000000000000000000a"
        , "address_0x000000000000000000000000000000000000000b"
        , "address_0x000000000000000000000000000000000000000c"
        , "address_0x000000000000000000000000000000000000000d"
        , "address_0x000000000000000000000000000000000000000e"
        , "address_0x000000000000000000000000000000000000000f"
        , "address_0x0000000000000000000000000000000000000010"
        , "address_0x0000000000000000000000000000000000000011"
        , "address_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/ported_static/stPreCompiledContracts/precomps_eip2929_cancun/precomps_eip2929_cancun.json",
        [ "yes23", "yes27", "yes38", "yes41", "yes52", "yes63", "yes74", "yes85", "yes96"
        , "yes107", "yes118", "yes129", "yes140", "yes151", "yes162", "yes173", "-yes10]"
        , "-yes12]", "yes_from_prague0", "yes_from_prague2", "yes_from_prague3"
        , "yes_from_prague4", "yes_from_prague5", "yes_from_prague6", "yes_from_prague7"
        , "yes_from_prague8", "yes_from_prague9", "yes_from_prague14", "yes_from_prague15"
        , "yes_from_prague16", "yes_from_prague17", "yes_from_prague18"
        , "yes_from_prague19", "-yes_from_prague1]", "yes_from_prague100"
        , "yes_from_prague101", "yes_from_prague102", "yes_from_prague103"
        , "yes_from_prague104", "-yes_from_prague10]", "-yes_from_prague11]"
        , "-yes_from_prague12]", "-yes_from_prague13]", "all_then_yes_from_prague1" ])
      , ("for_amsterdam/prague/eip7702_set_code_tx/set_code_txs_2/call_to_precompile_in_pointer_context.json",
        [ "precompile_0x000000000000000000000000000000000000000a"
        , "precompile_0x000000000000000000000000000000000000000b"
        , "precompile_0x000000000000000000000000000000000000000c"
        , "precompile_0x000000000000000000000000000000000000000d"
        , "precompile_0x000000000000000000000000000000000000000e"
        , "precompile_0x000000000000000000000000000000000000000f"
        , "precompile_0x0000000000000000000000000000000000000010"
        , "precompile_0x0000000000000000000000000000000000000011"
        , "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/prague/eip7702_set_code_tx/set_code_txs_2/pointer_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a"
        , "precompile_0x000000000000000000000000000000000000000b"
        , "precompile_0x000000000000000000000000000000000000000c"
        , "precompile_0x000000000000000000000000000000000000000d"
        , "precompile_0x000000000000000000000000000000000000000e"
        , "precompile_0x000000000000000000000000000000000000000f"
        , "precompile_0x0000000000000000000000000000000000000010"
        , "precompile_0x0000000000000000000000000000000000000011"
        , "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/shanghai/eip4895_withdrawals/withdrawals/withdrawing_to_precompiles.json",
        [ "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/spurious_dragon/eip161_state_trie_clearing/touched_account_emptiness/extcodehash_after_precompile_touch.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-funded_True-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-funded_False-touch_zero_value_call"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-funded_False-touch_zero_value_call" ])
      ]

-- Parse cases separately so an unsupported block or malformed transaction
-- in one case cannot hide the results of its siblings.
loadCases :: FilePath -> Map Text Text -> IO (Map Text (Either String Case))
loadCases path names = do
  raw <- readFixture path
  let check name fork = do
        value <- maybe (Left "Case missing from fixture") Right (Map.lookup name raw)
        bc <- JSON.parseEither parseJSON value
        unless (bc.network == fork) $ Left "Network differs from release index"
        pure bc
  pure (Map.mapWithKey check names)

runCase :: Either String Case -> Assertion
runCase = either assertFailure (runApp . runVMTest)

prepareTests :: IO TestTree
prepareTests = do
  (root, index) <- readIndex
  let files = Map.toList index
      fileTests (path, names) =
        withResource (loadCases (root </> path) names) (const $ pure ()) $ \getCases ->
          testGroup path
            [ testCase (Text.unpack name) $ getCases >>= runCase . (Map.! name)
            | name <- Map.keys names ]
      tests = testGroup "ethereum-tests" (map fileTests files)
      expected = [ "ethereum-tests." <> path <> "." <> Text.unpack name
                 | (path, names) <- files, name <- Map.keys names ]
  -- Check registration before applying any explicit Tasty -p filter.
  unless (testsNames mempty tests == expected) $
    fail "Registered blockchain tests differ from the fixture index"
  pure tests

-- Keep at most one fixture file in memory in the sequential benchmark.
allTestCases :: IO [Assertion]
allTestCases = do
  (root, index) <- readIndex
  pure [ loadCases (root </> path) names >>= mapM_ runCase
       | (path, names) <- Map.toList index ]

runVMTest :: App m => Case -> m ()
runVMTest fixture = do
  let check condition reason = unless condition (liftIO $ assertFailure reason)
      must x = either (liftIO . assertFailure) pure x
      header = fixture.firstHeader
  firstBlock <- must $ either (Left . show) Right (decodeBlock fixture.genesisRLP)
  check (firstBlock.header == header && null firstBlock.transactions && null firstBlock.withdrawals)
    "Genesis RLP disagrees with genesis header or body"
  preRoot <- must $ stateRoot fixture.pre
  check (preRoot == header.stateRoot) "Genesis state root disagrees with pre-state"
  chain <- foldM step (genesis fixture.chainId header fixture.pre) fixture.blocks
  check (headerHash chain.tip == fixture.lastHash) "Last block hash mismatch"
  liftIO $ compareWorld fixture.post chain.accounts
  where
    step chain (FixtureBlock bytes sidecar expectation) = do
      outcome <- case decodeBlock bytes of
        Left err -> pure (Left err)
        Right block -> do
          let network = scheduleAt fixture.network block.header.timestamp
          schedule <- maybe (liftIO $ assertFailure ("Missing blob schedule: " <> Text.unpack network))
                            pure (Map.lookup network fixture.blobSchedules)
          result <- applyBlock schedule chain block{suppliedAccessList = sidecar}
          pure ((block,) <$> result)
      case (expectation, outcome) of
        (Left reason, Left err)
          | matchesException reason err -> pure chain
          | otherwise -> liftIO $ assertFailure ("Expected " <> Text.unpack reason <> ", got " <> show err)
        (Left reason, Right _) -> liftIO $ assertFailure ("Accepted block; expected " <> Text.unpack reason)
        (Right _, Left err) -> liftIO $ assertFailure ("Rejected valid block: " <> show err)
        (Right expected, Right (block, result)) -> do
          let withdrawals = [(i,v,a,n) | Withdrawal i v a n <- block.withdrawals]
          liftIO $ either assertFailure pure $
            checkBlock expected block.header block.transactions withdrawals result.receipts
          pure result.chain

compareWorld :: World -> World -> Assertion
compareWorld expected actual =
  forM_ (Map.keys (Map.union expected actual)) $ \addr -> do
    let mismatch what = assertFailure $ "Post-state mismatch at " <> show addr <> ": " <> what
    case (Map.lookup addr expected, Map.lookup addr actual) of
      (Just want, Just got) -> do
        unless (want.nonce == got.nonce) $ mismatch "nonce"
        unless (want.balance == got.balance) $ mismatch "balance"
        unless (want.code == got.code) $ mismatch "code"
        case got.storage of
          ConcreteStore slots ->
            unless (want.storage == ConcreteStore (Map.filter (/= 0) slots)) $ mismatch "storage"
          _ -> mismatch "abstract storage"
      (Just _, Nothing) -> mismatch "missing account"
      _ -> mismatch "unexpected account"

-- The fixture can name several permissible rejection reasons. Never
-- accept a message revert, internal error or unrelated invalidity.
matchesException :: Text -> BlockError -> Bool
matchesException reason err = any (`elem` Text.splitOn "|" reason) (names err)
  where
    block e = ["BlockException." <> e]
    tx e = ["TransactionException." <> e]
    names = \case
      BlockTooLarge -> block "RLP_BLOCK_LIMIT_EXCEEDED"
      BadEncoding "Type 3 transaction: blob transaction cannot create a contract" -> tx "TYPE_3_TX_CONTRACT_CREATION"
      BadEncoding "Type 4 transaction: set-code transaction cannot create a contract" -> tx "TYPE_4_TX_CONTRACT_CREATION"
      BadEncoding _ -> block "RLP_STRUCTURES_ENCODING"
      BadHeader InvalidHeaderFormat -> block "INCORRECT_BLOCK_FORMAT"
      BadHeader MissingAccessListHash -> block "INVALID_BAL_HASH"
      BadHeader InvalidGasLimit -> block "INVALID_GASLIMIT"
      BadHeader InvalidGasUsed -> block "INVALID_GAS_USED"
      BadHeader InvalidBaseFee -> block "INVALID_BASEFEE_PER_GAS"
      BadHeader IncorrectExcessBlobGas -> block "INCORRECT_EXCESS_BLOB_GAS"
      BadHeader IncorrectBlobGasUsed -> block "INCORRECT_BLOB_GAS_USED"
      BadHeader BlobGasAboveLimit -> block "BLOB_GAS_USED_ABOVE_LIMIT"
      BadTransaction _ rejection -> tx $ case rejection of
        IntrinsicGasTooLow -> "INTRINSIC_GAS_TOO_LOW"
        BelowDataFloor -> "INTRINSIC_GAS_BELOW_FLOOR_GAS_COST"
        InitCodeTooLarge -> "INITCODE_SIZE_EXCEEDED"
        GasLimitTooHigh -> "GAS_LIMIT_EXCEEDS_MAXIMUM"
        NonceTooHigh -> "NONCE_IS_MAX"
        PriorityAboveMax -> "PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS"
        BlockGasExceeded -> "GAS_ALLOWANCE_EXCEEDED"
        BlockBlobGasExceeded -> "TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED"
        WrongChain -> "INVALID_CHAINID"
        InvalidSignature -> "INVALID_SIGNATURE_VRS"
        FeeBelowBase -> "INSUFFICIENT_MAX_FEE_PER_GAS"
        MissingBlobs -> "TYPE_3_TX_ZERO_BLOBS"
        TooManyBlobs -> "TYPE_3_TX_BLOB_COUNT_EXCEEDED"
        WrongBlobVersion -> "TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH"
        BlobFeeBelowBase -> "INSUFFICIENT_MAX_FEE_PER_BLOB_GAS"
        BlobCreation -> "TYPE_3_TX_CONTRACT_CREATION"
        SetCodeCreation -> "TYPE_4_TX_CONTRACT_CREATION"
        EmptyAuthorizations -> "TYPE_4_EMPTY_AUTHORIZATION_LIST"
        NonceMismatch Prelude.GT -> "NONCE_MISMATCH_TOO_HIGH"
        NonceMismatch _ -> "NONCE_MISMATCH_TOO_LOW"
        InsufficientFunds -> "INSUFFICIENT_ACCOUNT_FUNDS"
        InvalidSender -> "SENDER_NOT_EOA"
      MissingSystemCode _ -> block "SYSTEM_CONTRACT_EMPTY"
      SystemCallFailed{} -> block "SYSTEM_CONTRACT_CALL_FAILED"
      BadDeposit _ -> block "INVALID_DEPOSIT_EVENT_LAYOUT"
      BadRequests _ -> block "INVALID_REQUESTS"
      BadAccessListOrder -> block "INCORRECT_BLOCK_FORMAT"
      BadAccessList{} -> block "INVALID_BLOCK_ACCESS_LIST"
      BadAccessListHash{} -> block "INVALID_BAL_HASH"
      AccessListLimitExceeded{} -> block "BLOCK_ACCESS_LIST_GAS_LIMIT_EXCEEDED"
      BadWithdrawalsRoot -> block "INVALID_WITHDRAWALS_ROOT"
      BadGasUsed{} -> block "INVALID_GAS_USED"
      BadBlobGasUsed{} -> block "INCORRECT_BLOB_GAS_USED"
      _ -> []

-- BPO scenarios use the same EVM with a different blob schedule.
scheduleAt :: Text -> Word64 -> Text
scheduleAt network time = case network of
  "BPO2ToAmsterdamAtTime15k" -> "Amsterdam"
  "AmsterdamToBPOIncreaseAtTime15k" -> switchAt "Amsterdam" "AmsterdamBPOIncrease"
  "AmsterdamToBPODecreaseAtTime15k" -> switchAt "Amsterdam" "AmsterdamBPODecrease"
  _ -> network
  where
    switchAt before next = if time < 15000 then before else next

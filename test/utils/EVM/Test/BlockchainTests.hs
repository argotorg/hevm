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

data FixtureBlock = FixtureBlock ByteString (Either Text ExpectedBlock)

instance FromJSON FixtureBlock where
  parseJSON = JSON.withObject "block" $ \obj -> do
    ByteStringS bytes <- obj .: "rlp"
    expected <- obj .:? "expectException" >>= \case
      Just reason -> pure (Left reason)
      Nothing -> Right <$> parseJSON (JSON.Object obj)
    pure (FixtureBlock bytes expected)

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
  unless (skipped == 26855) $ fail "Unexpected temporary exclusions"
  pure enabled
  where
    pending :: [Text]
    pending =
      [ "for_amsterdam/amsterdam/"
      , "for_amsterdam/berlin/"
      , "for_amsterdam/byzantium/"
      , "for_amsterdam/cancun/create/"
      , "for_amsterdam/cancun/eip1153_tstore/"
      , "for_amsterdam/cancun/eip4788_beacon_root/"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/blob_gas_subtraction_tx.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/blob_tx_attribute_calldata_opcodes.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/blob_tx_attribute_gasprice_opcode.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/blob_tx_attribute_opcodes.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/blob_tx_attribute_value_opcode.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/insufficient_balance_blob_tx.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/insufficient_balance_blob_tx_combinations.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/invalid_blob_hash_versioning_multiple_txs.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/invalid_blob_hash_versioning_single_tx.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/invalid_block_blob_count.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/invalid_normal_gas.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/invalid_tx_blob_count.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/invalid_tx_max_fee_per_blob_gas.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/sufficient_balance_blob_tx.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/sufficient_balance_blob_tx_pre_fund_tx.json"
      , "for_amsterdam/cancun/eip4844_blobs/blob_txs/valid_blob_tx_combinations.json"
      , "for_amsterdam/cancun/eip4844_blobs/blobhash_opcode/"
      , "for_amsterdam/cancun/eip4844_blobs/blobhash_opcode_contexts/"
      , "for_amsterdam/cancun/eip4844_blobs/excess_blob_gas/"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile_gas/"
      , "for_amsterdam/cancun/eip5656_mcopy/"
      , "for_amsterdam/cancun/eip6780_selfdestruct/"
      , "for_amsterdam/cancun/eip7516_blobgasfee/"
      , "for_amsterdam/constantinople/"
      , "for_amsterdam/frontier/"
      , "for_amsterdam/homestead/"
      , "for_amsterdam/istanbul/"
      , "for_amsterdam/london/"
      , "for_amsterdam/mpt/"
      , "for_amsterdam/osaka/eip7594_peerdas/"
      , "for_amsterdam/osaka/eip7823_modexp_upper_bounds/"
      , "for_amsterdam/osaka/eip7825_transaction_gas_limit_cap/"
      , "for_amsterdam/osaka/eip7883_modexp_gas_increase/"
      , "for_amsterdam/osaka/eip7918_blob_reserve_price/"
      , "for_amsterdam/osaka/eip7934_block_rlp_limit/max_block_rlp_size/block_at_rlp_limit_with_logs.json"
      , "for_amsterdam/osaka/eip7934_block_rlp_limit/max_block_rlp_size/block_at_rlp_limit_with_withdrawals.json"
      , "for_amsterdam/osaka/eip7934_block_rlp_limit/max_block_rlp_size/block_rlp_size_at_limit_with_all_typed_transactions.json"
      , "for_amsterdam/osaka/eip7939_count_leading_zeros/"
      , "for_amsterdam/osaka/eip7951_p256verify_precompiles/"
      , "for_amsterdam/paris/"
      , "for_amsterdam/ported_static/stArgsZeroOneBalance/"
      , "for_amsterdam/ported_static/stAttackTest/"
      , "for_amsterdam/ported_static/stBadOpcode/"
      , "for_amsterdam/ported_static/stBugs/"
      , "for_amsterdam/ported_static/stCallCodes/"
      , "for_amsterdam/ported_static/stCallCreateCallCodeTest/"
      , "for_amsterdam/ported_static/stCodeCopyTest/"
      , "for_amsterdam/ported_static/stCodeSizeLimit/"
      , "for_amsterdam/ported_static/stCreate2/"
      , "for_amsterdam/ported_static/stCreateTest/"
      , "for_amsterdam/ported_static/stDelegatecallTestHomestead/"
      , "for_amsterdam/ported_static/stEIP1153_transientStorage/"
      , "for_amsterdam/ported_static/stEIP150Specific/"
      , "for_amsterdam/ported_static/stEIP150singleCodeGasPrices/"
      , "for_amsterdam/ported_static/stEIP1559/"
      , "for_amsterdam/ported_static/stEIP158Specific/"
      , "for_amsterdam/ported_static/stEIP2930/"
      , "for_amsterdam/ported_static/stEIP3607/"
      , "for_amsterdam/ported_static/stEIP3651_warmcoinbase/"
      , "for_amsterdam/ported_static/stEIP3855_push0/"
      , "for_amsterdam/ported_static/stEIP4844_blobtransactions/empty_blobhash_list/"
      , "for_amsterdam/ported_static/stEIP4844_blobtransactions/opcode_blobh_bounds/"
      , "for_amsterdam/ported_static/stEIP4844_blobtransactions/opcode_blobhash_out_of_range/"
      , "for_amsterdam/ported_static/stEIP4844_blobtransactions/wrong_blobhash_version/"
      , "for_amsterdam/ported_static/stEIP5656_MCOPY/"
      , "for_amsterdam/ported_static/stExample/"
      , "for_amsterdam/ported_static/stHomesteadSpecific/"
      , "for_amsterdam/ported_static/stInitCodeTest/"
      , "for_amsterdam/ported_static/stLogTests/"
      , "for_amsterdam/ported_static/stMemExpandingEIP150Calls/"
      , "for_amsterdam/ported_static/stMemoryStressTest/"
      , "for_amsterdam/ported_static/stMemoryTest/"
      , "for_amsterdam/ported_static/stNonZeroCallsTest/"
      , "for_amsterdam/ported_static/stPreCompiledContracts/"
      , "for_amsterdam/ported_static/stPreCompiledContracts2/"
      , "for_amsterdam/ported_static/stQuadraticComplexityTest/"
      , "for_amsterdam/ported_static/stRandom/"
      , "for_amsterdam/ported_static/stRandom2/"
      , "for_amsterdam/ported_static/stRecursiveCreate/"
      , "for_amsterdam/ported_static/stRefundTest/"
      , "for_amsterdam/ported_static/stReturnDataTest/"
      , "for_amsterdam/ported_static/stRevertTest/"
      , "for_amsterdam/ported_static/stSStoreTest/"
      , "for_amsterdam/ported_static/stSelfBalance/"
      , "for_amsterdam/ported_static/stShift/"
      , "for_amsterdam/ported_static/stSolidityTest/"
      , "for_amsterdam/ported_static/stSpecialTest/"
      , "for_amsterdam/ported_static/stStackTests/"
      , "for_amsterdam/ported_static/stStaticCall/"
      , "for_amsterdam/ported_static/stStaticFlagEnabled/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/"
      , "for_amsterdam/ported_static/stTransactionTest/"
      , "for_amsterdam/ported_static/stTransitionTest/"
      , "for_amsterdam/ported_static/stWalletTest/"
      , "for_amsterdam/ported_static/stZeroCallsRevert/"
      , "for_amsterdam/ported_static/stZeroCallsTest/"
      , "for_amsterdam/ported_static/stZeroKnowledge/"
      , "for_amsterdam/ported_static/vmArithmeticTest/"
      , "for_amsterdam/ported_static/vmBitwiseLogicOperation/"
      , "for_amsterdam/ported_static/vmIOandFlowOperations/"
      , "for_amsterdam/ported_static/vmLogTest/"
      , "for_amsterdam/ported_static/vmTests/"
      , "for_amsterdam/prague/eip2537_bls_12_381_precompiles/"
      , "for_amsterdam/prague/eip2935_historical_block_hashes_from_state/"
      , "for_amsterdam/prague/eip6110_deposits/"
      , "for_amsterdam/prague/eip7002_el_triggerable_withdrawals/"
      , "for_amsterdam/prague/eip7251_consolidations/"
      , "for_amsterdam/prague/eip7623_increase_calldata_cost/"
      , "for_amsterdam/prague/eip7685_general_purpose_el_requests/"
      , "for_amsterdam/prague/eip7702_set_code_tx/calls/"
      , "for_amsterdam/prague/eip7702_set_code_tx/gas/"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/address_from_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/authorization_reusing_nonce.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/call_into_chain_delegating_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/call_into_self_delegating_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/creating_delegation_designation_contract.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/creating_tx_to_contract_creator.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegated_eoa_can_send_creating_tx.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_and_set.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_and_set_preserves_storage.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_failing_tx.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_preserves_storage.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_storage_readable_in_later_tx.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_tx_to.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/deploying_delegation_designation_contract.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/empty_authorization_list.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/eoa_tx_after_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_chain_delegating_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_self_delegating_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_self_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/invalid_transaction_after_authorization.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/many_delegations.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/nonce_overflow_after_first_authorization.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/nonce_validity.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/reset_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/self_code_on_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/self_sponsored_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_address_and_authority_warm_state.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_address_and_authority_warm_state_call_types.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_all_invalid_authorization_tuples.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_call_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_from_account_with_non_delegating_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_max_depth_call_stack.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_multiple_first_valid_authorization_tuples_same_signer.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_multiple_valid_authorization_tuples_first_invalid_same_signer.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_multiple_valid_authorization_tuples_same_signer_increasing_nonce.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_multiple_valid_authorization_tuples_same_signer_increasing_nonce_self_sponsored.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_account_deployed_in_same_tx.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_contract_creator.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_log.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_non_empty_storage_non_zero_nonce.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_precompile.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_caller.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_destruct.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_destructing_account_deployed_in_same_tx.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_sstore.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_sstore_then_sload.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_system_contract.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_tstore_available_at_correct_address.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_tstore_reentry.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_transaction_fee_validations.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_using_chain_specific_id.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_using_valid_synthetic_signatures.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/signature_s_out_of_range.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/tx_into_chain_delegating_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/tx_into_self_delegating_set_code.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/valid_tx_invalid_auth_signature.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/valid_tx_invalid_chain_id.json"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs_2/"
      , "for_amsterdam/shanghai/"
      , "for_amsterdam/spurious_dragon/"
      , "for_amsterdam/tangerine_whistle/"
      , "for_amsterdambpodecrease/"
      , "for_amsterdambpoincrease/"
      , "for_amsterdamtobpodecreaseattime15k/"
      , "for_amsterdamtobpoincreaseattime15k/"
      , "for_bpo2toamsterdamattime15k/"
      ]
    pendingVariants :: Map FilePath [Text]
    pendingVariants = Map.fromList
      [ ("for_amsterdam/osaka/eip7934_block_rlp_limit/max_block_rlp_size/block_at_rlp_size_limit_boundary.json",
        [ "-max_rlp_size]", "max_rlp_size_minus_1_byte" ])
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
    step chain (FixtureBlock bytes expectation) = do
      outcome <- case decodeBlock bytes of
        Left err -> pure (Left err)
        Right block -> do
          let network = scheduleAt fixture.network block.header.timestamp
          schedule <- maybe (liftIO $ assertFailure ("Missing blob schedule: " <> Text.unpack network))
                            pure (Map.lookup network fixture.blobSchedules)
          result <- applyBlock schedule chain block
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

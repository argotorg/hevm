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
  unless (skipped == 3645) $ fail "Unexpected temporary exclusions"
  pure enabled
  where
    pending :: [Text]
    pending =
      [ "for_amsterdam/amsterdam/eip7708_eth_transfer_logs/eip_mainnet/selfdestruct_mainnet.json"
      , "for_amsterdam/amsterdam/eip7708_eth_transfer_logs/transfer_logs/selfdestruct_then_transfer_same_block.json"
      , "for_amsterdam/amsterdam/eip7708_eth_transfer_logs/transfer_logs/selfdestruct_to_system_address.json"
      , "for_amsterdam/amsterdam/eip7708_eth_transfer_logs/transfer_logs/selfdestruct_with_value_emits_log.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists/bal_selfdestruct_to_coinbase.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_cross_index/bal_withdrawals_and_dequeues_net_balance_at_last_index.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip2935/bal_2935_selfdestruct_to_history_storage.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip4788/bal_4788_selfdestruct_to_beacon_root.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip4895/bal_withdrawal_and_selfdestruct.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip7702/bal_selfdestruct_to_7702_delegation.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip7708/"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip8282/bal_builder_deposits_and_exits_same_block.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_eip8282/bal_builder_request_dequeue.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_invalid/"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_opcodes/bal_create2_selfdestruct_then_recreate_and_write.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_opcodes/bal_create_selfdestruct_to_self_with_call.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_opcodes/bal_create_storage_op_then_selfdestruct_same_tx.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_opcodes/bal_dirty_account_selfdestruct.json"
      , "for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_system_call_reads/"
      , "for_amsterdam/amsterdam/eip7997_deterministic_factory_contract/factory/factory_receives_balance_via_selfdestruct.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_call/call_value_to_pre_existing_selfdestructed_account.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_call/call_value_to_self_destructed_header_gas_used.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_call/call_value_to_self_destructed_same_tx_account.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_call/call_zero_value_to_self_destructed_same_tx_account.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_create/selfdestruct_in_create_tx_initcode.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_pricing/selfdestruct_new_beneficiary_scales_with_cpsb.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_existing_beneficiary_no_state_gas.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_new_beneficiary_account_write_cost.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_new_beneficiary_header_gas_used.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_new_beneficiary_state_gas.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_new_beneficiary_state_gas_boundary.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_state_gas_refilled_on_ancestor_revert.json"
      , "for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_to_self_in_create_tx.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/eip_mainnet/selfdestruct_funds_new_account.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/same_tx_created_selfdestruct_self_burn.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/same_tx_created_selfdestruct_to_fresh_beneficiary.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/selfdestruct_account_write_receipt_pin.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/selfdestruct_alive_beneficiary_no_account_write.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/selfdestruct_codebearing_zero_balance_beneficiary_no_account_write.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/selfdestruct_new_beneficiary_execution_gas.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/selfdestruct_oog_boundary.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/selfdestruct_value_to_precompile_beneficiary.json"
      , "for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/selfdestruct_gas/two_selfdestructs_to_same_beneficiary.json"
      , "for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/eip_mainnet/"
      , "for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/create2_redeploy_over_remnant.json"
      , "for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/created_coinbase_initcode_selfdestruct_keeps_priority_fee.json"
      , "for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/created_coinbase_selfdestruct_keeps_priority_fee.json"
      , "for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/deployed_code_selfdestruct_clears_code.json"
      , "for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/deterministic_factory_redeploy_takes_balance.json"
      , "for_amsterdam/amsterdam/eip8282_builder_execution_requests/builder_deposit_disable/"
      , "for_amsterdam/amsterdam/eip8282_builder_execution_requests/builder_deposits/builder_deposit_backlog_with_new_requests.json"
      , "for_amsterdam/amsterdam/eip8282_builder_execution_requests/builder_exit_disable/"
      , "for_amsterdam/amsterdam/eip8282_builder_execution_requests/builder_exits/builder_exit_backlog_with_new_requests.json"
      , "for_amsterdam/amsterdam/eip8282_builder_execution_requests/eip_mainnet/"
      , "for_amsterdam/amsterdam/eip8282_builder_execution_requests/modified_builder_contract/system_contract_errors.json"
      , "for_amsterdam/cancun/eip4788_beacon_root/beacon_root_contract/beacon_root_selfdestruct.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/call_opcode_types.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/external_vectors.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/invalid_inputs.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile/valid_inputs.json"
      , "for_amsterdam/cancun/eip4844_blobs/point_evaluation_precompile_gas/"
      , "for_amsterdam/cancun/eip6780_selfdestruct/collision_selfdestruct/"
      , "for_amsterdam/cancun/eip6780_selfdestruct/dynamic_create2_selfdestruct_collision/"
      , "for_amsterdam/cancun/eip6780_selfdestruct/reentrancy_selfdestruct_revert/"
      , "for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct_revert/"
      , "for_amsterdam/frontier/create/create_suicide_during_init/"
      , "for_amsterdam/frontier/opcodes/all_opcodes/all_opcodes.json"
      , "for_amsterdam/mpt/account_trie_structure/account_deleted_and_recreated_same_block.json"
      , "for_amsterdam/mpt/account_trie_structure/code_hash_flip_with_account_shape_change.json"
      , "for_amsterdam/mpt/account_trie_structure/delete_and_update_survivor_same_block.json"
      , "for_amsterdam/mpt/account_trie_structure/delete_collapses_under_controlled_parent.json"
      , "for_amsterdam/mpt/account_trie_structure/delete_from_three_child_branch.json"
      , "for_amsterdam/mpt/account_trie_structure/delete_resurrect_delete_across_blocks.json"
      , "for_amsterdam/mpt/account_trie_structure/mass_delete_sixteen_to_one.json"
      , "for_amsterdam/mpt/account_trie_structure/resurrection_via_withdrawal.json"
      , "for_amsterdam/mpt/account_trie_structure/storage_root_flip_with_account_shape_change.json"
      , "for_amsterdam/osaka/eip7951_p256verify_precompiles/"
      , "for_amsterdam/paris/"
      , "for_amsterdam/ported_static/stCallCreateCallCodeTest/create_init_fail_bad_jump_destination/"
      , "for_amsterdam/ported_static/stCallCreateCallCodeTest/create_init_fail_bad_jump_destination2/"
      , "for_amsterdam/ported_static/stCallCreateCallCodeTest/create_init_fail_stack_size_larger_than1024/"
      , "for_amsterdam/ported_static/stCallCreateCallCodeTest/create_init_fail_stack_underflow/"
      , "for_amsterdam/ported_static/stCallCreateCallCodeTest/create_init_fail_undefined_instruction2/"
      , "for_amsterdam/ported_static/stCreate2/create2_contract_suicide_during_init_then_store_then_return/"
      , "for_amsterdam/ported_static/stCreate2/create2collision_selfdestructed/"
      , "for_amsterdam/ported_static/stCreate2/create2collision_selfdestructed2/"
      , "for_amsterdam/ported_static/stCreate2/create2collision_selfdestructed_revert/"
      , "for_amsterdam/ported_static/stEIP150singleCodeGasPrices/eip2929_minus_ff/"
      , "for_amsterdam/ported_static/stEIP158Specific/call_one_v_call_suicide/"
      , "for_amsterdam/ported_static/stEIP158Specific/call_one_v_call_suicide2/"
      , "for_amsterdam/ported_static/stInitCodeTest/transaction_create_auto_suicide_contract/"
      , "for_amsterdam/ported_static/stInitCodeTest/transaction_create_suicide_in_initcode/"
      , "for_amsterdam/ported_static/stNonZeroCallsTest/non_zero_value_suicide/"
      , "for_amsterdam/ported_static/stNonZeroCallsTest/non_zero_value_suicide_to_empty_paris/"
      , "for_amsterdam/ported_static/stNonZeroCallsTest/non_zero_value_suicide_to_non_non_zero_balance/"
      , "for_amsterdam/ported_static/stNonZeroCallsTest/non_zero_value_suicide_to_one_storage_key_paris/"
      , "for_amsterdam/ported_static/stRandom/random_statetest14/"
      , "for_amsterdam/ported_static/stRandom/random_statetest147/"
      , "for_amsterdam/ported_static/stRandom/random_statetest173/"
      , "for_amsterdam/ported_static/stRandom/random_statetest198/"
      , "for_amsterdam/ported_static/stRandom/random_statetest201/"
      , "for_amsterdam/ported_static/stRandom/random_statetest212/"
      , "for_amsterdam/ported_static/stRandom/random_statetest22/"
      , "for_amsterdam/ported_static/stRandom/random_statetest232/"
      , "for_amsterdam/ported_static/stRandom/random_statetest273/"
      , "for_amsterdam/ported_static/stRandom/random_statetest282/"
      , "for_amsterdam/ported_static/stRandom/random_statetest287/"
      , "for_amsterdam/ported_static/stRandom/random_statetest376/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest401/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest409/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest487/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest495/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest559/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest581/"
      , "for_amsterdam/ported_static/stRandom2/random_statetest635/"
      , "for_amsterdam/ported_static/stRefundTest/refund_tx_to_suicide/"
      , "for_amsterdam/ported_static/stSpecialTest/failed_tx_xcf416c53_paris/"
      , "for_amsterdam/ported_static/stStaticCall/static_ab_acalls_suicide0/"
      , "for_amsterdam/ported_static/stStaticCall/static_callcodecallcodecall_110_suicide_end/"
      , "for_amsterdam/ported_static/stStaticCall/static_callcodecallcodecall_110_suicide_end2/"
      , "for_amsterdam/ported_static/stStaticCall/static_create_contract_suicide_during_init_then_store_then_return/"
      , "for_amsterdam/ported_static/stStaticCall/static_create_contract_suicide_during_init_with_value/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/ab_acalls_suicide0/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/double_selfdestruct_test/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/extcodecopy/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/multi_selfdestruct/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/suicide_caller/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/suicide_caller_addres_too_big_left/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/suicide_caller_addres_too_big_right/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/suicide_not_existing_account/"
      , "for_amsterdam/ported_static/stSystemOperationsTest/suicide_origin/"
      , "for_amsterdam/ported_static/stTransactionTest/suicides_and_internal_call_suicides_bonus_gas_at_call/"
      , "for_amsterdam/ported_static/stTransactionTest/suicides_and_internal_call_suicides_bonus_gas_at_call_failed/"
      , "for_amsterdam/ported_static/stTransactionTest/suicides_and_internal_call_suicides_success/"
      , "for_amsterdam/ported_static/stTransactionTest/suicides_stop_after_suicide/"
      , "for_amsterdam/ported_static/stWalletTest/wallet_kill/"
      , "for_amsterdam/prague/eip2537_bls_12_381_precompiles/"
      , "for_amsterdam/prague/eip7702_set_code_tx/set_code_txs_2/pointer_resets_an_empty_code_account_with_storage.json"
      , "for_amsterdam/shanghai/eip4895_withdrawals/withdrawals/self_destructing_account.json"
      , "for_amsterdam/spurious_dragon/eip161_state_trie_clearing/touched_account_emptiness/selfdestruct_beneficiary_charge_after_precompile_touch.json"
      , "for_bpo2toamsterdamattime15k/amsterdam/eip8282_builder_execution_requests/"
      ]
    pendingVariants :: Map FilePath [Text]
    pendingVariants = Map.fromList
      [ ("for_amsterdam/amsterdam/eip2780_reduce_intrinsic_tx_gas/top_frame_charges/initcode_selfdestruct_keeps_top_frame_state_charge.json",
        [ "non" ])
      , ("for_amsterdam/amsterdam/eip2780_reduce_intrinsic_tx_gas/value_moving_transactions/value_move_to_precompiles.json",
        [ "precompile_0x000000000000000000000000000000000000000a"
        , "precompile_0x000000000000000000000000000000000000000b"
        , "precompile_0x000000000000000000000000000000000000000c"
        , "precompile_0x000000000000000000000000000000000000000d"
        , "precompile_0x000000000000000000000000000000000000000e"
        , "precompile_0x000000000000000000000000000000000000000f"
        , "precompile_0x0000000000000000000000000000000000000010"
        , "precompile_0x0000000000000000000000000000000000000011"
        , "precompile_0x0000000000000000000000000000000000000100" ])
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists/bal_cross_tx_balance_dependency.json",
        [ "funding_method_selfdestruct" ])
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists/bal_gas_limit_boundary.json",
        [ "below_boundary" ])
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists/bal_gas_limit_boundary_storage_keys.json",
        [ "below_boundary" ])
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
      , ("for_amsterdam/amsterdam/eip7928_block_level_access_lists/block_access_lists_opcodes/bal_create2_selfdestruct_then_recreate_same_block.json",
        [ "with_balance" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_delegation_pointer/account_state_gas_via_delegation_pointer.json",
        [ "state_op_SELFDESTRUCT" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_ordering/state_charge_oog_full_burn_no_state_credit.json",
        [ "selfdestruct_beneficiary" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/create_tx_selfdestruct_initcode_state_gas.json",
        [ "value1_to_self", "value1_to_empty", "value1_to_existing" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_selfdestruct/selfdestruct_new_beneficiary_charge_on_frame_failure.json",
        [ "revert" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_system_calls/system_call_execution_boundary.json",
        [ "builder_exit", "builder_deposit" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_system_calls/system_call_execution_grant.json",
        [ "builder_exit", "builder_deposit" ])
      , ("for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/state_gas_system_calls/system_call_reservoir_boundary.json",
        [ "builder_exit", "builder_deposit" ])
      , ("for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/create_transaction_initcode_selfdestruct.json",
        [ "kept" ])
      , ("for_amsterdam/amsterdam/eip8246_selfdestruct_no_burn/selfdestruct_no_burn/selfdestructing_initcode_preserves_balance.json",
        [ "post_send_opcode_SELFDESTRUCT-post_send_count_1"
        , "post_send_opcode_SELFDESTRUCT-post_send_count_3"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-eoa-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_0]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALL-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-eoa-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-self-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_1-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_CALLCODE-post_send_count_3-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-no_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-revert-precompile-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE-initial_balance_1]"
        , "[fork_Amsterdam-blockchain_test-success-precompile-with_storage-post_send_opcode_SELFDESTRUCT-post_send_count_0-create_opcode_CREATE2-initial_balance_1]" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/builder_deposits/builder_deposit_requests.json",
        [ "multiple_block_fee_increments", "single_block_single_builder_deposit_from_eoa"
        , "single_block_builder_deposit_below_raised_fee"
        , "single_block_single_builder_deposit_max_values"
        , "single_block_max_builder_deposits_from_contract"
        , "single_block_single_builder_deposit_zero_fields"
        , "single_block_single_builder_deposit_excess_value"
        , "single_block_single_builder_deposit_above_minimum"
        , "single_block_single_builder_deposit_from_contract"
        , "single_block_multiple_builder_deposits_last_reverts"
        , "single_block_multiple_builder_deposits_first_reverts"
        , "single_block_multiple_builder_deposits_from_same_eoa"
        , "single_block_carry_over_builder_deposits_from_contract"
        , "single_block_multiple_builder_deposits_from_different_eoa"
        , "single_block_multiple_builder_deposits_from_contract_last_reverts"
        , "single_block_multiple_builder_deposits_from_contract_first_reverts" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/builder_exits/builder_exit_requests.json",
        [ "multiple_block_fee_increments", "single_block_single_builder_exit_from_eoa"
        , "single_block_builder_exit_below_raised_fee"
        , "single_block_single_builder_exit_all_zeros"
        , "single_block_single_builder_exit_excess_fee"
        , "single_block_single_builder_exit_max_values"
        , "single_block_max_builder_exits_from_contract"
        , "single_block_single_builder_exit_from_contract"
        , "single_block_multiple_builder_exits_last_reverts"
        , "single_block_multiple_builder_exits_first_reverts"
        , "single_block_multiple_builder_exits_from_same_eoa"
        , "single_block_carry_over_builder_exits_from_contract"
        , "single_block_multiple_builder_exits_from_different_eoa"
        , "single_block_multiple_builder_exits_from_contract_last_reverts"
        , "single_block_multiple_builder_exits_from_contract_first_reverts" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/modified_builder_contract/extra_builder_deposits.json",
        [ "1_builder_deposit_request", "max_builder_deposit_requests"
        , "max_plus_2_builder_deposit_requests" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/modified_builder_contract/extra_builder_exits.json",
        [ "1_builder_exit_request", "max_builder_exit_requests"
        , "max_plus_2_builder_exit_requests" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/modified_builder_contract/partial_request_records.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/modified_builder_contract/system_contract_logs.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/fee_decays_to_minimum.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/fee_getter.json",
        [ "request_class_BuilderExitRequest-blockchain_test-queued_beyond_target"
        , "request_class_BuilderDepositRequest-blockchain_test-queued_beyond_target" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/fee_getter_inhibited.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/request_from_initcode.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/request_from_set_code_delegated_account.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/request_gas_boundary.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/request_overpayment.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/amsterdam/eip8282_builder_execution_requests/request_predeploys/requests_exhaust_block_gas.json",
        [ "request_class_BuilderExitRequest-blockchain_test-full_block"
        , "request_class_BuilderDepositRequest-blockchain_test-full_block" ])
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
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/calling_from_new_contract_to_pre_existing_contract.json",
        [ "selfdestruct_contract_initial_balance_1" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/calling_from_pre_existing_contract_to_new_contract.json",
        [ "pre_existing_contract_initial_balance_1" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/create_and_destroy_multiple_contracts_same_tx.json",
        [ "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/create_multiple_contracts_destroy_one_then_destroy_other_next_tx.json",
        [ "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/create_selfdestruct_same_tx.json",
        [ "selfdestruct_contract_initial_balance_100000"
        , "multiple_calls_single_self_recipient", "multiple_calls_single_sendall_recipient"
        , "multiple_calls_multiple_sendall_recipients"
        , "multiple_calls_multiple_repeating_sendall_recipients_including_self" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/create_selfdestruct_same_tx_increased_nonce.json",
        [ "multiple_calls_single beneficiary"
        , "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/parent_creates_child_selfdestruct_one.json",
        [ "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/recreate_self_destructed_contract_different_txs.json",
        [ "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/recursive_contract_creation_and_selfdestruct.json",
        [ "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/self_destructing_initcode.json",
        [ "selfdestruct_contract_initial_balance_100000", "call_times_2" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/self_destructing_initcode_create_tx.json",
        [ "tx_value_100000", "selfdestruct_contract_initial_balance_100000" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/selfdestruct_created_same_block_different_tx.json",
        [ "call_times_10", "selfdestruct_contract_initial_balance_1" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct/selfdestruct_pre_existing.json",
        [ "multiple_calls_single_sendall_recipient"
        , "multiple_calls_multiple_sendall_recipients"
        , "multiple_calls_multiple_repeating_sendall_recipients_including_self"
        , "-selfdestruct_contract_initial_balance_100000-single_call]" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct_finalization/recreate_in_later_block.json",
        [ "funded" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct_finalization/selfdestruct_clears_nonce_and_storage.json",
        [ "funded" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct_finalization/selfdestruct_in_delegate_context.json",
        [ "funded" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct_finalization/selfdestruct_sequences.json",
        [ "funded", "case09_self_send", "case05_other_send", "case10_self_send_send"
        , "case12_self_send_self", "case06_other_send_send", "case08_other_send_self"
        , "case11_self_send_other", "case07_other_send_other" ])
      , ("for_amsterdam/cancun/eip6780_selfdestruct/selfdestruct_finalization/selfdestruct_to_self_keeps_existing_balance.json",
        [ "funded" ])
      , ("for_amsterdam/constantinople/eip1052_extcodehash/extcodehash/extcodehash_after_selfdestruct.json",
        [ "pre_existing" ])
      , ("for_amsterdam/constantinople/eip1052_extcodehash/extcodehash/extcodehash_call_to_selfdestruct.json",
        [ "-call_opcode_CALL-" ])
      , ("for_amsterdam/constantinople/eip1052_extcodehash/extcodehash/extcodehash_empty_account_variants.json",
        [ "selfdestruct" ])
      , ("for_amsterdam/constantinople/eip1052_extcodehash/extcodehash/extcodehash_subcall_selfdestruct.json",
        [ "pre_existing" ])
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
      , ("for_amsterdam/frontier/scenarios/scenarios/scenarios.json",
        [ "test_program_program_SUICIDE" ])
      , ("for_amsterdam/frontier/validation/header/block_gas_limit_below_minimum.json",
        [ "minimum_minus_one" ])
      , ("for_amsterdam/ported_static/stArgsZeroOneBalance/suicide_non_const/suicide_non_const.json",
        [ "v1" ])
      , ("for_amsterdam/ported_static/stBadOpcode/invalid_addr/invalid_addr.json",
        [ "ok80", "ok81", "ok82", "ok83", "ok84" ])
      , ("for_amsterdam/ported_static/stCallCodes/call_chain/three_level_call_chain_suicide_end.json",
        [ "call_call_call", "callcode_call_call", "call_call_delegatecall"
        , "callcode_callcode_call", "callcode_call_delegatecall"
        , "callcode_delegatecall_call", "delegatecall_callcode_call"
        , "callcode_callcode_delegatecall", "delegatecall_delegatecall_call"
        , "callcode_delegatecall_delegatecall", "delegatecall_callcode_delegatecall"
        , "delegatecall_delegatecall_delegatecall" ])
      , ("for_amsterdam/ported_static/stCallCodes/call_chain/three_level_call_chain_suicide_end_with_value.json",
        [ "call_call_call", "callcode_call_call", "call_call_delegatecall"
        , "callcode_callcode_call", "callcode_call_delegatecall"
        , "callcode_delegatecall_call", "delegatecall_callcode_call"
        , "callcode_callcode_delegatecall", "delegatecall_delegatecall_call"
        , "callcode_delegatecall_delegatecall", "delegatecall_callcode_delegatecall"
        , "delegatecall_delegatecall_delegatecall" ])
      , ("for_amsterdam/ported_static/stCallCodes/call_chain/three_level_call_chain_suicide_middle.json",
        [ "call_call_call", "callcode_call_call", "-call_callcode_call]"
        , "call_call_delegatecall", "-call_callcode_callcode]", "-call_delegatecall_call]"
        , "callcode_call_delegatecall", "-call_callcode_delegatecall]"
        , "-call_delegatecall_callcode]", "-call_delegatecall_delegatecall]" ])
      , ("for_amsterdam/ported_static/stCallCodes/call_chain/two_level_call_chain_suicide_end.json",
        [ "-call_call]", "-call_callcode]", "-call_delegatecall]" ])
      , ("for_amsterdam/ported_static/stCallCreateCallCodeTest/create_fail_balance_too_low/create_fail_balance_too_low.json",
        [ "v0" ])
      , ("for_amsterdam/ported_static/stCallCreateCallCodeTest/create_init_oo_gfor_create/create_init_oo_gfor_create.json",
        [ "g1" ])
      , ("for_amsterdam/ported_static/stCreate2/create2_init_codes/create2_init_codes.json",
        [ "d6" ])
      , ("for_amsterdam/ported_static/stCreate2/create2_smart_init_code/create2_smart_init_code.json",
        [ "d0" ])
      , ("for_amsterdam/ported_static/stCreate2/create2_suicide/create2_suicide.json",
        [ "d2", "d3", "d6", "d7" ])
      , ("for_amsterdam/ported_static/stEIP1559/base_fee_diff_places_osaka/base_fee_diff_places.json",
        [ "d23" ])
      , ("for_amsterdam/ported_static/stEIP1559/gas_price_diff_places_osaka/gas_price_diff_places.json",
        [ "d23" ])
      , ("for_amsterdam/ported_static/stEIP2930/varied_context/varied_context.json",
        [ "callReadSuicideValid", "callWriteSuicideValid", "callReadSuicideInvalid"
        , "callWriteSuicideInvalid" ])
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
      , ("for_amsterdam/ported_static/stRefundTest/refund_call_to_suicide_no_storage/refund_call_to_suicide_no_storage.json",
        [ "d1" ])
      , ("for_amsterdam/ported_static/stRefundTest/refund_call_to_suicide_storage/refund_call_to_suicide_storage.json",
        [ "d1" ])
      , ("for_amsterdam/ported_static/stRefundTest/refund_call_to_suicide_twice/refund_call_to_suicide_twice.json",
        [ "d1" ])
      , ("for_amsterdam/ported_static/stRefundTest/refund_suicide50procent_cap/refund_suicide50procent_cap.json",
        [ "full_grant" ])
      , ("for_amsterdam/ported_static/stSpecialTest/eoa_empty_paris/origin_empty_paris.json",
        [ "tx_value_0", "gas_limit_reduction_1" ])
      , ("for_amsterdam/ported_static/stStaticCall/static_refund_call_to_suicide_twice/static_refund_call_to_suicide_twice.json",
        [ "d1" ])
      , ("for_amsterdam/ported_static/stSystemOperationsTest/double_selfdestruct_touch_paris/double_selfdestruct_touch_paris.json",
        [ "tx_value_1", "tx_value_2" ])
      , ("for_amsterdam/ported_static/stTransactionTest/opcodes_transaction_init/opcodes_transaction_init.json",
        [ "selfdestruct" ])
      , ("for_amsterdam/ported_static/vmTests/suicide/suicide.json",
        [ "caller", "random" ])
      , ("for_amsterdam/prague/eip7685_general_purpose_el_requests/multi_type_requests/invalid_multi_type_requests.json",
        [ "single_builderexit_empty_requests_list"
        , "single_builderdeposit_empty_requests_list" ])
      , ("for_amsterdam/prague/eip7685_general_purpose_el_requests/multi_type_requests/valid_multi_type_requests.json",
        [ "builderdeposit+builderexit+consolidation+deposit+withdrawal_from_same_tx"
        , "builderdeposit+builderexit+consolidation+withdrawal+deposit_from_same_tx"
        , "builderdeposit+builderexit+deposit+consolidation+withdrawal_from_same_tx"
        , "builderdeposit+builderexit+deposit+withdrawal+consolidation_from_same_tx"
        , "builderdeposit+builderexit+withdrawal+consolidation+deposit_from_same_tx"
        , "builderdeposit+builderexit+withdrawal+deposit+consolidation_from_same_tx"
        , "builderdeposit+consolidation+builderexit+deposit+withdrawal_from_same_tx"
        , "builderdeposit+consolidation+builderexit+withdrawal+deposit_from_same_tx"
        , "builderdeposit+consolidation+deposit+builderexit+withdrawal_from_same_tx"
        , "builderdeposit+consolidation+deposit+withdrawal+builderexit_from_same_tx"
        , "builderdeposit+consolidation+withdrawal+builderexit+deposit_from_same_tx"
        , "builderdeposit+consolidation+withdrawal+deposit+builderexit_from_same_tx"
        , "builderdeposit+deposit+builderexit+consolidation+withdrawal_from_same_tx"
        , "builderdeposit+deposit+builderexit+withdrawal+consolidation_from_same_tx"
        , "builderdeposit+deposit+consolidation+builderexit+withdrawal_from_same_tx"
        , "builderdeposit+deposit+consolidation+withdrawal+builderexit_from_same_tx"
        , "builderdeposit+deposit+withdrawal+builderexit+consolidation_from_same_tx"
        , "builderdeposit+deposit+withdrawal+consolidation+builderexit_from_same_tx"
        , "builderdeposit+withdrawal+builderexit+consolidation+deposit_from_same_tx"
        , "builderdeposit+withdrawal+builderexit+deposit+consolidation_from_same_tx"
        , "builderdeposit+withdrawal+consolidation+builderexit+deposit_from_same_tx"
        , "builderdeposit+withdrawal+consolidation+deposit+builderexit_from_same_tx"
        , "builderdeposit+withdrawal+deposit+builderexit+consolidation_from_same_tx"
        , "builderdeposit+withdrawal+deposit+consolidation+builderexit_from_same_tx"
        , "builderexit+builderdeposit+consolidation+deposit+withdrawal_from_same_tx"
        , "builderexit+builderdeposit+consolidation+withdrawal+deposit_from_same_tx"
        , "builderexit+builderdeposit+deposit+consolidation+withdrawal_from_same_tx"
        , "builderexit+builderdeposit+deposit+withdrawal+consolidation_from_same_tx"
        , "builderexit+builderdeposit+withdrawal+consolidation+deposit_from_same_tx"
        , "builderexit+builderdeposit+withdrawal+deposit+consolidation_from_same_tx"
        , "builderexit+consolidation+builderdeposit+deposit+withdrawal_from_same_tx"
        , "builderexit+consolidation+builderdeposit+withdrawal+deposit_from_same_tx"
        , "builderexit+consolidation+deposit+builderdeposit+withdrawal_from_same_tx"
        , "builderexit+consolidation+deposit+withdrawal+builderdeposit_from_same_tx"
        , "builderexit+consolidation+withdrawal+builderdeposit+deposit_from_same_tx"
        , "builderexit+consolidation+withdrawal+deposit+builderdeposit_from_same_tx"
        , "builderexit+deposit+builderdeposit+consolidation+withdrawal_from_same_tx"
        , "builderexit+deposit+builderdeposit+withdrawal+consolidation_from_same_tx"
        , "builderexit+deposit+consolidation+builderdeposit+withdrawal_from_same_tx"
        , "builderexit+deposit+consolidation+withdrawal+builderdeposit_from_same_tx"
        , "builderexit+deposit+withdrawal+builderdeposit+consolidation_from_same_tx"
        , "builderexit+deposit+withdrawal+consolidation+builderdeposit_from_same_tx"
        , "builderexit+withdrawal+builderdeposit+consolidation+deposit_from_same_tx"
        , "builderexit+withdrawal+builderdeposit+deposit+consolidation_from_same_tx"
        , "builderexit+withdrawal+consolidation+builderdeposit+deposit_from_same_tx"
        , "builderexit+withdrawal+consolidation+deposit+builderdeposit_from_same_tx"
        , "builderexit+withdrawal+deposit+builderdeposit+consolidation_from_same_tx"
        , "builderexit+withdrawal+deposit+consolidation+builderdeposit_from_same_tx"
        , "consolidation+builderdeposit+builderexit+deposit+withdrawal_from_same_tx"
        , "consolidation+builderdeposit+builderexit+withdrawal+deposit_from_same_tx"
        , "consolidation+builderdeposit+deposit+builderexit+withdrawal_from_same_tx"
        , "consolidation+builderdeposit+deposit+withdrawal+builderexit_from_same_tx"
        , "consolidation+builderdeposit+withdrawal+builderexit+deposit_from_same_tx"
        , "consolidation+builderdeposit+withdrawal+deposit+builderexit_from_same_tx"
        , "consolidation+builderexit+builderdeposit+deposit+withdrawal_from_same_tx"
        , "consolidation+builderexit+builderdeposit+withdrawal+deposit_from_same_tx"
        , "consolidation+builderexit+deposit+builderdeposit+withdrawal_from_same_tx"
        , "consolidation+builderexit+deposit+withdrawal+builderdeposit_from_same_tx"
        , "consolidation+builderexit+withdrawal+builderdeposit+deposit_from_same_tx"
        , "consolidation+builderexit+withdrawal+deposit+builderdeposit_from_same_tx"
        , "consolidation+deposit+builderdeposit+builderexit+withdrawal_from_same_tx"
        , "consolidation+deposit+builderdeposit+withdrawal+builderexit_from_same_tx"
        , "consolidation+deposit+builderexit+builderdeposit+withdrawal_from_same_tx"
        , "consolidation+deposit+builderexit+withdrawal+builderdeposit_from_same_tx"
        , "consolidation+deposit+withdrawal+builderdeposit+builderexit_from_same_tx"
        , "consolidation+deposit+withdrawal+builderexit+builderdeposit_from_same_tx"
        , "consolidation+withdrawal+builderdeposit+builderexit+deposit_from_same_tx"
        , "consolidation+withdrawal+builderdeposit+deposit+builderexit_from_same_tx"
        , "consolidation+withdrawal+builderexit+builderdeposit+deposit_from_same_tx"
        , "consolidation+withdrawal+builderexit+deposit+builderdeposit_from_same_tx"
        , "consolidation+withdrawal+deposit+builderdeposit+builderexit_from_same_tx"
        , "consolidation+withdrawal+deposit+builderexit+builderdeposit_from_same_tx"
        , "deposit+builderdeposit+builderexit+consolidation+withdrawal_from_same_tx"
        , "deposit+builderdeposit+builderexit+withdrawal+consolidation_from_same_tx"
        , "deposit+builderdeposit+consolidation+builderexit+withdrawal_from_same_tx"
        , "deposit+builderdeposit+consolidation+withdrawal+builderexit_from_same_tx"
        , "deposit+builderdeposit+withdrawal+builderexit+consolidation_from_same_tx"
        , "deposit+builderdeposit+withdrawal+consolidation+builderexit_from_same_tx"
        , "deposit+builderexit+builderdeposit+consolidation+withdrawal_from_same_tx"
        , "deposit+builderexit+builderdeposit+withdrawal+consolidation_from_same_tx"
        , "deposit+builderexit+consolidation+builderdeposit+withdrawal_from_same_tx"
        , "deposit+builderexit+consolidation+withdrawal+builderdeposit_from_same_tx"
        , "deposit+builderexit+withdrawal+builderdeposit+consolidation_from_same_tx"
        , "deposit+builderexit+withdrawal+consolidation+builderdeposit_from_same_tx"
        , "deposit+consolidation+builderdeposit+builderexit+withdrawal_from_same_tx"
        , "deposit+consolidation+builderdeposit+withdrawal+builderexit_from_same_tx"
        , "deposit+consolidation+builderexit+builderdeposit+withdrawal_from_same_tx"
        , "deposit+consolidation+builderexit+withdrawal+builderdeposit_from_same_tx"
        , "deposit+consolidation+withdrawal+builderdeposit+builderexit_from_same_tx"
        , "deposit+consolidation+withdrawal+builderexit+builderdeposit_from_same_tx"
        , "deposit+withdrawal+builderdeposit+builderexit+consolidation_from_same_tx"
        , "deposit+withdrawal+builderdeposit+consolidation+builderexit_from_same_tx"
        , "deposit+withdrawal+builderexit+builderdeposit+consolidation_from_same_tx"
        , "deposit+withdrawal+builderexit+consolidation+builderdeposit_from_same_tx"
        , "deposit+withdrawal+consolidation+builderdeposit+builderexit_from_same_tx"
        , "deposit+withdrawal+consolidation+builderexit+builderdeposit_from_same_tx"
        , "withdrawal+builderdeposit+builderexit+consolidation+deposit_from_same_tx"
        , "withdrawal+builderdeposit+builderexit+deposit+consolidation_from_same_tx"
        , "withdrawal+builderdeposit+consolidation+builderexit+deposit_from_same_tx"
        , "withdrawal+builderdeposit+consolidation+deposit+builderexit_from_same_tx"
        , "withdrawal+builderdeposit+deposit+builderexit+consolidation_from_same_tx"
        , "withdrawal+builderdeposit+deposit+consolidation+builderexit_from_same_tx"
        , "withdrawal+builderexit+builderdeposit+consolidation+deposit_from_same_tx"
        , "withdrawal+builderexit+builderdeposit+deposit+consolidation_from_same_tx"
        , "withdrawal+builderexit+consolidation+builderdeposit+deposit_from_same_tx"
        , "withdrawal+builderexit+consolidation+deposit+builderdeposit_from_same_tx"
        , "withdrawal+builderexit+deposit+builderdeposit+consolidation_from_same_tx"
        , "withdrawal+builderexit+deposit+consolidation+builderdeposit_from_same_tx"
        , "withdrawal+consolidation+builderdeposit+builderexit+deposit_from_same_tx"
        , "withdrawal+consolidation+builderdeposit+deposit+builderexit_from_same_tx"
        , "withdrawal+consolidation+builderexit+builderdeposit+deposit_from_same_tx"
        , "withdrawal+consolidation+builderexit+deposit+builderdeposit_from_same_tx"
        , "withdrawal+consolidation+deposit+builderdeposit+builderexit_from_same_tx"
        , "withdrawal+consolidation+deposit+builderexit+builderdeposit_from_same_tx"
        , "withdrawal+deposit+builderdeposit+builderexit+consolidation_from_same_tx"
        , "withdrawal+deposit+builderdeposit+consolidation+builderexit_from_same_tx"
        , "withdrawal+deposit+builderexit+builderdeposit+consolidation_from_same_tx"
        , "withdrawal+deposit+builderexit+consolidation+builderdeposit_from_same_tx"
        , "withdrawal+deposit+consolidation+builderdeposit+builderexit_from_same_tx"
        , "withdrawal+deposit+consolidation+builderexit+builderdeposit_from_same_tx"
        , "builderdeposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa"
        , "builderdeposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+deposit_from_eoa"
        , "builderdeposit_from_eoa+builderexit_from_eoa+deposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa"
        , "builderdeposit_from_eoa+builderexit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa"
        , "builderdeposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+deposit_from_eoa"
        , "builderdeposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+consolidation_from_eoa"
        , "builderdeposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+deposit_from_eoa+withdrawal_from_eoa"
        , "builderdeposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+deposit_from_eoa"
        , "builderdeposit_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa"
        , "builderdeposit_from_eoa+consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa"
        , "builderdeposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+deposit_from_eoa"
        , "builderdeposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderexit_from_eoa"
        , "builderdeposit_from_eoa+deposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa"
        , "builderdeposit_from_eoa+deposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa"
        , "builderdeposit_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+withdrawal_from_eoa"
        , "builderdeposit_from_eoa+deposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderexit_from_eoa"
        , "builderdeposit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+consolidation_from_eoa"
        , "builderdeposit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderexit_from_eoa"
        , "builderdeposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+consolidation_from_eoa+deposit_from_eoa"
        , "builderdeposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+deposit_from_eoa+consolidation_from_eoa"
        , "builderdeposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderexit_from_eoa+deposit_from_eoa"
        , "builderdeposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderexit_from_eoa"
        , "builderdeposit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa"
        , "builderdeposit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa"
        , "builderexit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa"
        , "builderexit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+deposit_from_eoa"
        , "builderexit_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa"
        , "builderexit_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa"
        , "builderexit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+deposit_from_eoa"
        , "builderexit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+consolidation_from_eoa"
        , "builderexit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+withdrawal_from_eoa"
        , "builderexit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+deposit_from_eoa"
        , "builderexit_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa"
        , "builderexit_from_eoa+consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa"
        , "builderexit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+deposit_from_eoa"
        , "builderexit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderdeposit_from_eoa"
        , "builderexit_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa"
        , "builderexit_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa"
        , "builderexit_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa"
        , "builderexit_from_eoa+deposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa"
        , "builderexit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa"
        , "builderexit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa"
        , "builderexit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+deposit_from_eoa"
        , "builderexit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+consolidation_from_eoa"
        , "builderexit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+deposit_from_eoa"
        , "builderexit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderdeposit_from_eoa"
        , "builderexit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa"
        , "builderexit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa"
        , "consolidation_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+deposit_from_eoa+withdrawal_from_eoa"
        , "consolidation_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+deposit_from_eoa"
        , "consolidation_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa"
        , "consolidation_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa"
        , "consolidation_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+deposit_from_eoa"
        , "consolidation_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderexit_from_eoa"
        , "consolidation_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+withdrawal_from_eoa"
        , "consolidation_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+deposit_from_eoa"
        , "consolidation_from_eoa+builderexit_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa"
        , "consolidation_from_eoa+builderexit_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa"
        , "consolidation_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+deposit_from_eoa"
        , "consolidation_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderdeposit_from_eoa"
        , "consolidation_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa"
        , "consolidation_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa"
        , "consolidation_from_eoa+deposit_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa"
        , "consolidation_from_eoa+deposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa"
        , "consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa"
        , "consolidation_from_eoa+deposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa"
        , "consolidation_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+deposit_from_eoa"
        , "consolidation_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+builderexit_from_eoa"
        , "consolidation_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+deposit_from_eoa"
        , "consolidation_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+deposit_from_eoa+builderdeposit_from_eoa"
        , "consolidation_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa"
        , "consolidation_from_eoa+withdrawal_from_eoa+deposit_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa"
        , "deposit_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa"
        , "deposit_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa"
        , "deposit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+withdrawal_from_eoa"
        , "deposit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderexit_from_eoa"
        , "deposit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+consolidation_from_eoa"
        , "deposit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderexit_from_eoa"
        , "deposit_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa"
        , "deposit_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa"
        , "deposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa"
        , "deposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa"
        , "deposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa"
        , "deposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa"
        , "deposit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+withdrawal_from_eoa"
        , "deposit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa"
        , "deposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+withdrawal_from_eoa"
        , "deposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa"
        , "deposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa"
        , "deposit_from_eoa+consolidation_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa"
        , "deposit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa"
        , "deposit_from_eoa+withdrawal_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa"
        , "deposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa"
        , "deposit_from_eoa+withdrawal_from_eoa+builderexit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa"
        , "deposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa"
        , "deposit_from_eoa+withdrawal_from_eoa+consolidation_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa"
        , "deposit_over_cap+withdrawal_over_cap+consolidation_over_cap+builderdeposit_over_cap+builderexit_over_cap"
        , "withdrawal_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+deposit_from_eoa"
        , "withdrawal_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+deposit_from_eoa+consolidation_from_eoa"
        , "withdrawal_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+deposit_from_eoa"
        , "withdrawal_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderexit_from_eoa"
        , "withdrawal_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa"
        , "withdrawal_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa"
        , "withdrawal_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+deposit_from_eoa"
        , "withdrawal_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+consolidation_from_eoa"
        , "withdrawal_from_eoa+builderexit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+deposit_from_eoa"
        , "withdrawal_from_eoa+builderexit_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderdeposit_from_eoa"
        , "withdrawal_from_eoa+builderexit_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa"
        , "withdrawal_from_eoa+builderexit_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa"
        , "withdrawal_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+deposit_from_eoa"
        , "withdrawal_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+deposit_from_eoa+builderexit_from_eoa"
        , "withdrawal_from_eoa+consolidation_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+deposit_from_eoa"
        , "withdrawal_from_eoa+consolidation_from_eoa+builderexit_from_eoa+deposit_from_eoa+builderdeposit_from_eoa"
        , "withdrawal_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa"
        , "withdrawal_from_eoa+consolidation_from_eoa+deposit_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa"
        , "withdrawal_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa"
        , "withdrawal_from_eoa+deposit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa"
        , "withdrawal_from_eoa+deposit_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa+consolidation_from_eoa"
        , "withdrawal_from_eoa+deposit_from_eoa+builderexit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa"
        , "withdrawal_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderdeposit_from_eoa+builderexit_from_eoa"
        , "withdrawal_from_eoa+deposit_from_eoa+consolidation_from_eoa+builderexit_from_eoa+builderdeposit_from_eoa"
        , "builderdeposit_from_contract+builderexit_from_contract+consolidation_from_contract+deposit_from_contract+withdrawal_from_contract"
        , "builderdeposit_from_contract+builderexit_from_contract+consolidation_from_contract+withdrawal_from_contract+deposit_from_contract"
        , "builderdeposit_from_contract+builderexit_from_contract+deposit_from_contract+consolidation_from_contract+withdrawal_from_contract"
        , "builderdeposit_from_contract+builderexit_from_contract+deposit_from_contract+withdrawal_from_contract+consolidation_from_contract"
        , "builderdeposit_from_contract+builderexit_from_contract+withdrawal_from_contract+consolidation_from_contract+deposit_from_contract"
        , "builderdeposit_from_contract+builderexit_from_contract+withdrawal_from_contract+deposit_from_contract+consolidation_from_contract"
        , "builderdeposit_from_contract+consolidation_from_contract+builderexit_from_contract+deposit_from_contract+withdrawal_from_contract"
        , "builderdeposit_from_contract+consolidation_from_contract+builderexit_from_contract+withdrawal_from_contract+deposit_from_contract"
        , "builderdeposit_from_contract+consolidation_from_contract+deposit_from_contract+builderexit_from_contract+withdrawal_from_contract"
        , "builderdeposit_from_contract+consolidation_from_contract+deposit_from_contract+withdrawal_from_contract+builderexit_from_contract"
        , "builderdeposit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderexit_from_contract+deposit_from_contract"
        , "builderdeposit_from_contract+consolidation_from_contract+withdrawal_from_contract+deposit_from_contract+builderexit_from_contract"
        , "builderdeposit_from_contract+deposit_from_contract+builderexit_from_contract+consolidation_from_contract+withdrawal_from_contract"
        , "builderdeposit_from_contract+deposit_from_contract+builderexit_from_contract+withdrawal_from_contract+consolidation_from_contract"
        , "builderdeposit_from_contract+deposit_from_contract+consolidation_from_contract+builderexit_from_contract+withdrawal_from_contract"
        , "builderdeposit_from_contract+deposit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderexit_from_contract"
        , "builderdeposit_from_contract+deposit_from_contract+withdrawal_from_contract+builderexit_from_contract+consolidation_from_contract"
        , "builderdeposit_from_contract+deposit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderexit_from_contract"
        , "builderdeposit_from_contract+withdrawal_from_contract+builderexit_from_contract+consolidation_from_contract+deposit_from_contract"
        , "builderdeposit_from_contract+withdrawal_from_contract+builderexit_from_contract+deposit_from_contract+consolidation_from_contract"
        , "builderdeposit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderexit_from_contract+deposit_from_contract"
        , "builderdeposit_from_contract+withdrawal_from_contract+consolidation_from_contract+deposit_from_contract+builderexit_from_contract"
        , "builderdeposit_from_contract+withdrawal_from_contract+deposit_from_contract+builderexit_from_contract+consolidation_from_contract"
        , "builderdeposit_from_contract+withdrawal_from_contract+deposit_from_contract+consolidation_from_contract+builderexit_from_contract"
        , "builderexit_from_contract+builderdeposit_from_contract+consolidation_from_contract+deposit_from_contract+withdrawal_from_contract"
        , "builderexit_from_contract+builderdeposit_from_contract+consolidation_from_contract+withdrawal_from_contract+deposit_from_contract"
        , "builderexit_from_contract+builderdeposit_from_contract+deposit_from_contract+consolidation_from_contract+withdrawal_from_contract"
        , "builderexit_from_contract+builderdeposit_from_contract+deposit_from_contract+withdrawal_from_contract+consolidation_from_contract"
        , "builderexit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+consolidation_from_contract+deposit_from_contract"
        , "builderexit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+deposit_from_contract+consolidation_from_contract"
        , "builderexit_from_contract+consolidation_from_contract+builderdeposit_from_contract+deposit_from_contract+withdrawal_from_contract"
        , "builderexit_from_contract+consolidation_from_contract+builderdeposit_from_contract+withdrawal_from_contract+deposit_from_contract"
        , "builderexit_from_contract+consolidation_from_contract+deposit_from_contract+builderdeposit_from_contract+withdrawal_from_contract"
        , "builderexit_from_contract+consolidation_from_contract+deposit_from_contract+withdrawal_from_contract+builderdeposit_from_contract"
        , "builderexit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderdeposit_from_contract+deposit_from_contract"
        , "builderexit_from_contract+consolidation_from_contract+withdrawal_from_contract+deposit_from_contract+builderdeposit_from_contract"
        , "builderexit_from_contract+deposit_from_contract+builderdeposit_from_contract+consolidation_from_contract+withdrawal_from_contract"
        , "builderexit_from_contract+deposit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+consolidation_from_contract"
        , "builderexit_from_contract+deposit_from_contract+consolidation_from_contract+builderdeposit_from_contract+withdrawal_from_contract"
        , "builderexit_from_contract+deposit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderdeposit_from_contract"
        , "builderexit_from_contract+deposit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+consolidation_from_contract"
        , "builderexit_from_contract+deposit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderdeposit_from_contract"
        , "builderexit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+consolidation_from_contract+deposit_from_contract"
        , "builderexit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+deposit_from_contract+consolidation_from_contract"
        , "builderexit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderdeposit_from_contract+deposit_from_contract"
        , "builderexit_from_contract+withdrawal_from_contract+consolidation_from_contract+deposit_from_contract+builderdeposit_from_contract"
        , "builderexit_from_contract+withdrawal_from_contract+deposit_from_contract+builderdeposit_from_contract+consolidation_from_contract"
        , "builderexit_from_contract+withdrawal_from_contract+deposit_from_contract+consolidation_from_contract+builderdeposit_from_contract"
        , "consolidation_from_contract+builderdeposit_from_contract+builderexit_from_contract+deposit_from_contract+withdrawal_from_contract"
        , "consolidation_from_contract+builderdeposit_from_contract+builderexit_from_contract+withdrawal_from_contract+deposit_from_contract"
        , "consolidation_from_contract+builderdeposit_from_contract+deposit_from_contract+builderexit_from_contract+withdrawal_from_contract"
        , "consolidation_from_contract+builderdeposit_from_contract+deposit_from_contract+withdrawal_from_contract+builderexit_from_contract"
        , "consolidation_from_contract+builderdeposit_from_contract+withdrawal_from_contract+builderexit_from_contract+deposit_from_contract"
        , "consolidation_from_contract+builderdeposit_from_contract+withdrawal_from_contract+deposit_from_contract+builderexit_from_contract"
        , "consolidation_from_contract+builderexit_from_contract+builderdeposit_from_contract+deposit_from_contract+withdrawal_from_contract"
        , "consolidation_from_contract+builderexit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+deposit_from_contract"
        , "consolidation_from_contract+builderexit_from_contract+deposit_from_contract+builderdeposit_from_contract+withdrawal_from_contract"
        , "consolidation_from_contract+builderexit_from_contract+deposit_from_contract+withdrawal_from_contract+builderdeposit_from_contract"
        , "consolidation_from_contract+builderexit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+deposit_from_contract"
        , "consolidation_from_contract+builderexit_from_contract+withdrawal_from_contract+deposit_from_contract+builderdeposit_from_contract"
        , "consolidation_from_contract+deposit_from_contract+builderdeposit_from_contract+builderexit_from_contract+withdrawal_from_contract"
        , "consolidation_from_contract+deposit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+builderexit_from_contract"
        , "consolidation_from_contract+deposit_from_contract+builderexit_from_contract+builderdeposit_from_contract+withdrawal_from_contract"
        , "consolidation_from_contract+deposit_from_contract+builderexit_from_contract+withdrawal_from_contract+builderdeposit_from_contract"
        , "consolidation_from_contract+deposit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+builderexit_from_contract"
        , "consolidation_from_contract+deposit_from_contract+withdrawal_from_contract+builderexit_from_contract+builderdeposit_from_contract"
        , "consolidation_from_contract+withdrawal_from_contract+builderdeposit_from_contract+builderexit_from_contract+deposit_from_contract"
        , "consolidation_from_contract+withdrawal_from_contract+builderdeposit_from_contract+deposit_from_contract+builderexit_from_contract"
        , "consolidation_from_contract+withdrawal_from_contract+builderexit_from_contract+builderdeposit_from_contract+deposit_from_contract"
        , "consolidation_from_contract+withdrawal_from_contract+builderexit_from_contract+deposit_from_contract+builderdeposit_from_contract"
        , "consolidation_from_contract+withdrawal_from_contract+deposit_from_contract+builderdeposit_from_contract+builderexit_from_contract"
        , "consolidation_from_contract+withdrawal_from_contract+deposit_from_contract+builderexit_from_contract+builderdeposit_from_contract"
        , "deposit_from_contract+builderdeposit_from_contract+builderexit_from_contract+consolidation_from_contract+withdrawal_from_contract"
        , "deposit_from_contract+builderdeposit_from_contract+builderexit_from_contract+withdrawal_from_contract+consolidation_from_contract"
        , "deposit_from_contract+builderdeposit_from_contract+consolidation_from_contract+builderexit_from_contract+withdrawal_from_contract"
        , "deposit_from_contract+builderdeposit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderexit_from_contract"
        , "deposit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+builderexit_from_contract+consolidation_from_contract"
        , "deposit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderexit_from_contract"
        , "deposit_from_contract+builderexit_from_contract+builderdeposit_from_contract+consolidation_from_contract+withdrawal_from_contract"
        , "deposit_from_contract+builderexit_from_contract+builderdeposit_from_contract+withdrawal_from_contract+consolidation_from_contract"
        , "deposit_from_contract+builderexit_from_contract+consolidation_from_contract+builderdeposit_from_contract+withdrawal_from_contract"
        , "deposit_from_contract+builderexit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderdeposit_from_contract"
        , "deposit_from_contract+builderexit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+consolidation_from_contract"
        , "deposit_from_contract+builderexit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderdeposit_from_contract"
        , "deposit_from_contract+consolidation_from_contract+builderdeposit_from_contract+builderexit_from_contract+withdrawal_from_contract"
        , "deposit_from_contract+consolidation_from_contract+builderdeposit_from_contract+withdrawal_from_contract+builderexit_from_contract"
        , "deposit_from_contract+consolidation_from_contract+builderexit_from_contract+builderdeposit_from_contract+withdrawal_from_contract"
        , "deposit_from_contract+consolidation_from_contract+builderexit_from_contract+withdrawal_from_contract+builderdeposit_from_contract"
        , "deposit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderdeposit_from_contract+builderexit_from_contract"
        , "deposit_from_contract+consolidation_from_contract+withdrawal_from_contract+builderexit_from_contract+builderdeposit_from_contract"
        , "deposit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+builderexit_from_contract+consolidation_from_contract"
        , "deposit_from_contract+withdrawal_from_contract+builderdeposit_from_contract+consolidation_from_contract+builderexit_from_contract"
        , "deposit_from_contract+withdrawal_from_contract+builderexit_from_contract+builderdeposit_from_contract+consolidation_from_contract"
        , "deposit_from_contract+withdrawal_from_contract+builderexit_from_contract+consolidation_from_contract+builderdeposit_from_contract"
        , "deposit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderdeposit_from_contract+builderexit_from_contract"
        , "deposit_from_contract+withdrawal_from_contract+consolidation_from_contract+builderexit_from_contract+builderdeposit_from_contract"
        , "withdrawal_from_contract+builderdeposit_from_contract+builderexit_from_contract+consolidation_from_contract+deposit_from_contract"
        , "withdrawal_from_contract+builderdeposit_from_contract+builderexit_from_contract+deposit_from_contract+consolidation_from_contract"
        , "withdrawal_from_contract+builderdeposit_from_contract+consolidation_from_contract+builderexit_from_contract+deposit_from_contract"
        , "withdrawal_from_contract+builderdeposit_from_contract+consolidation_from_contract+deposit_from_contract+builderexit_from_contract"
        , "withdrawal_from_contract+builderdeposit_from_contract+deposit_from_contract+builderexit_from_contract+consolidation_from_contract"
        , "withdrawal_from_contract+builderdeposit_from_contract+deposit_from_contract+consolidation_from_contract+builderexit_from_contract"
        , "withdrawal_from_contract+builderexit_from_contract+builderdeposit_from_contract+consolidation_from_contract+deposit_from_contract"
        , "withdrawal_from_contract+builderexit_from_contract+builderdeposit_from_contract+deposit_from_contract+consolidation_from_contract"
        , "withdrawal_from_contract+builderexit_from_contract+consolidation_from_contract+builderdeposit_from_contract+deposit_from_contract"
        , "withdrawal_from_contract+builderexit_from_contract+consolidation_from_contract+deposit_from_contract+builderdeposit_from_contract"
        , "withdrawal_from_contract+builderexit_from_contract+deposit_from_contract+builderdeposit_from_contract+consolidation_from_contract"
        , "withdrawal_from_contract+builderexit_from_contract+deposit_from_contract+consolidation_from_contract+builderdeposit_from_contract"
        , "withdrawal_from_contract+consolidation_from_contract+builderdeposit_from_contract+builderexit_from_contract+deposit_from_contract"
        , "withdrawal_from_contract+consolidation_from_contract+builderdeposit_from_contract+deposit_from_contract+builderexit_from_contract"
        , "withdrawal_from_contract+consolidation_from_contract+builderexit_from_contract+builderdeposit_from_contract+deposit_from_contract"
        , "withdrawal_from_contract+consolidation_from_contract+builderexit_from_contract+deposit_from_contract+builderdeposit_from_contract"
        , "withdrawal_from_contract+consolidation_from_contract+deposit_from_contract+builderdeposit_from_contract+builderexit_from_contract"
        , "withdrawal_from_contract+consolidation_from_contract+deposit_from_contract+builderexit_from_contract+builderdeposit_from_contract"
        , "withdrawal_from_contract+deposit_from_contract+builderdeposit_from_contract+builderexit_from_contract+consolidation_from_contract"
        , "withdrawal_from_contract+deposit_from_contract+builderdeposit_from_contract+consolidation_from_contract+builderexit_from_contract"
        , "withdrawal_from_contract+deposit_from_contract+builderexit_from_contract+builderdeposit_from_contract+consolidation_from_contract"
        , "withdrawal_from_contract+deposit_from_contract+builderexit_from_contract+consolidation_from_contract+builderdeposit_from_contract"
        , "withdrawal_from_contract+deposit_from_contract+consolidation_from_contract+builderdeposit_from_contract+builderexit_from_contract"
        , "withdrawal_from_contract+deposit_from_contract+consolidation_from_contract+builderexit_from_contract+builderdeposit_from_contract" ])
      , ("for_amsterdam/prague/eip7685_general_purpose_el_requests/multi_type_requests/withdrawals_credited_before_request_system_call.json",
        [ "request_class_BuilderExitRequest", "request_class_BuilderDepositRequest" ])
      , ("for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_destruct.json",
        [ "balance_1-external_sendall_recipient_True"
        , "tx_value_1-balance_0-external_sendall_recipient_True" ])
      , ("for_amsterdam/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_destructing_account_deployed_in_same_tx.json",
        [ "balance_1-external_sendall_recipient_True" ])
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
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/initcode_selfdestruct_to_self.json",
        [ "has_balance" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_send_to_sender.json",
        [ "has_balance" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_state_access_boundary.json",
        [ "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-cold-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-warm-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-cold-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-warm-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-warm-contract-exact_gas]" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_to_account.json",
        [ "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-cold-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-warm-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-cold-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-warm-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-cold-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-warm-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-cold-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-warm-eoa-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-same_tx-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-cold-eoa-exact_gas_minus_1]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-same_tx-warm-eoa-exact_gas_minus_1]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-cold-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-alive_beneficiary-has_balance-pre_deploy-warm-contract-exact_gas]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-cold-eoa-exact_gas_minus_1]"
        , "[fork_Amsterdam-blockchain_test-dead_beneficiary-has_balance-pre_deploy-warm-eoa-exact_gas_minus_1]" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_to_precompile.json",
        [ "dead_beneficiary-has_balance", "-has_balance-same_tx-exact_gas]"
        , "-has_balance-pre_deploy-exact_gas]" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_to_precompile_state_access_boundary.json",
        [ "-alive_beneficiary-has_balance-same_tx-exact_gas]"
        , "-alive_beneficiary-has_balance-pre_deploy-exact_gas]" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_to_self.json",
        [ "-same_tx-has_balance-exact_gas]" ])
      , ("for_amsterdam/tangerine_whistle/eip150_operation_gas_costs/eip150_selfdestruct/selfdestruct_to_system_contract.json",
        [ "-has_balance-same_tx-exact_gas]", "-has_balance-pre_deploy-exact_gas]" ])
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

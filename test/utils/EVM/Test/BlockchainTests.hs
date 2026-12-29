{-|
Module      : EVM.Test.BlockchainTests
Description : Running the ethereum/tests blockchain tests

Discover cases from the independent index generated during fixture extraction.
Keep the large JSON files alive only while their tests are running.
-}
module EVM.Test.BlockchainTests (prepareTests, allTestCases) where

import EVM (defaultVMOpts, initialContract, makeVm, setEIP4788Storage, setEIP2935Storage)
import EVM.Blob qualified as Blob
import EVM.Effects
import EVM.Expr (maybeLitAddrSimp)
import EVM.FeeSchedule (feeSchedule)
import EVM.Fetch qualified
import EVM.Stepper qualified
import EVM.Transaction
import EVM.Types hiding (Block, Case, Env)
import EVM.UnitTest (writeTrace)

import Optics.Core
import Control.Monad
import Control.Monad.ST (stToIO)
import Control.Monad.IO.Class (liftIO)
import Data.Aeson ((.:), (.:?), FromJSON (..))
import Data.Aeson qualified as JSON
import Data.Aeson.Types qualified as JSON
import Data.Bifunctor (first)
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe (fromJust, fromMaybe, listToMaybe)
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Word (Word64)
import GHC.Generics (Generic)
import System.Environment (getEnv)
import System.FilePath ((</>), takeDirectory)
import Witch (into)

import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.Runners (testsNames)

data Which = Pre | Post

-- EIP-4895: Withdrawal from beacon chain
data Withdrawal = Withdrawal
  { wAddress :: Addr
  , wAmount  :: W256  -- amount in Gwei
  } deriving (Show, Eq)

data Block = Block
  { coinbase    :: Addr
  , difficulty  :: W256
  , mixHash     :: W256
  , gasLimit    :: Word64
  , gasUsed     :: Word64
  , baseFee     :: W256
  , number      :: W256
  , timestamp   :: W256
  , txs         :: [Transaction]
  , beaconRoot  :: W256
  , parentHash  :: W256
  , withdrawals :: [Withdrawal]
  , excessBlobGas :: Word64
  } deriving Show

data BlockchainContract = BlockchainContract
  { code    :: ByteStringS
  , nonce   :: W64
  , balance :: W256
  , storage :: Map W256 W256
  } deriving (Eq, Show, Generic)

instance FromJSON BlockchainContract

asBCContract :: Contract -> BlockchainContract
asBCContract c = BlockchainContract code nonce balance storage
  where
    code = case c.code of
      (RuntimeCode (ConcreteRuntimeCode bs)) -> ByteStringS bs
      _ -> internalError "Expected concrete contract"
    nonce = fromJust c.nonce
    balance = forceLit (c.balance)
    storage = fromConcrete c.storage

makeContract :: BlockchainContract -> Contract
makeContract (BlockchainContract (ByteStringS code) nonce balance storage) =
    initialContract (RuntimeCode (ConcreteRuntimeCode code))
      & set #nonce    (Just nonce)
      & set #balance  (Lit balance)
      & set #storage (ConcreteStore storage)
      & set #origStorage (ConcreteStore storage)

type BlockchainContracts = Map Addr BlockchainContract

data Case = Case
  { vmOpts          :: VMOpts Concrete
  , checkedTx       :: CheckedTx
  , checkContracts  :: Map (Expr EAddr) Contract
  , expectedGasUsed :: Word64
  , testExpectation :: BlockchainContracts
  , caseWithdrawals :: [Withdrawal]
  } deriving Show

data BlockchainCase = BlockchainCase
  { blocks  :: [FixtureBlock]
  , pre     :: BlockchainContracts
  , post    :: BlockchainContracts
  , network :: Text
  , chainId :: W256
  , blobSchedules :: Map Text Blob.BlobSchedule
  } deriving Show

data FixtureBlock = Valid Block | ExpectedInvalid String
  deriving Show

-- From the tests@v21.0.3 blockchain_test index.
expectedCounts :: Map Text Int
expectedCounts = Map.singleton "Osaka" 17463

type CaseIndex = Map FilePath (Map Text Text)

readFixture :: FromJSON a => FilePath -> IO a
readFixture path = JSON.eitherDecodeFileStrict' path >>= either
  (\err -> fail $ path <> ": " <> err) pure

readIndex :: IO (FilePath, CaseIndex)
readIndex = do
  root <- getEnv "HEVM_ETHEREUM_TESTS_REPO"
  index <- readFixture (takeDirectory root </> "cases.json")
  let selected = Map.filter (not . Map.null) $
        Map.map (Map.filter (\fork -> Map.member fork expectedCounts)) index
      counts = Map.fromListWith (+)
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
  unless (skipped == 4805) $ fail "Unexpected temporary exclusions"
  pure enabled
  where
    pending :: [Text]
    pending =
      [ "for_osaka/amsterdam/"
      , "for_osaka/cancun/eip1153_tstore/tstorage_clear_after_tx/"
      , "for_osaka/cancun/eip4788_beacon_root/beacon_root_contract/multi_block_beacon_root_timestamp_calls.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/insufficient_balance_blob_tx.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/insufficient_balance_blob_tx_combinations.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_blob_hash_versioning_multiple_txs.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_blob_hash_versioning_single_tx.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_blob_tx_contract_creation.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_block_blob_count.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_normal_gas.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_tx_blob_count.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/invalid_tx_max_fee_per_blob_gas.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs/sufficient_balance_blob_tx_pre_fund_tx.json"
      , "for_osaka/cancun/eip4844_blobs/blob_txs_full/"
      , "for_osaka/cancun/eip4844_blobs/blobhash_opcode/blobhash_invalid_blob_index.json"
      , "for_osaka/cancun/eip4844_blobs/blobhash_opcode/blobhash_multiple_txs_in_block.json"
      , "for_osaka/cancun/eip4844_blobs/blobhash_opcode/blobhash_scenarios.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/correct_decreasing_blob_gas_costs.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/correct_increasing_blob_gas_costs.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_blob_gas_used_in_header.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_excess_blob_gas_above_target_change.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_excess_blob_gas_change.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_excess_blob_gas_target_blobs_increase_from_zero.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_negative_excess_blob_gas.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_non_multiple_excess_blob_gas.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_static_excess_blob_gas.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_static_excess_blob_gas_from_zero_on_blobs_above_target.json"
      , "for_osaka/cancun/eip4844_blobs/excess_blob_gas/invalid_zero_excess_blob_gas_in_header.json"
      , "for_osaka/cancun/eip4844_blobs/point_evaluation_precompile/call_opcode_types.json"
      , "for_osaka/cancun/eip4844_blobs/point_evaluation_precompile/external_vectors.json"
      , "for_osaka/cancun/eip4844_blobs/point_evaluation_precompile/invalid_inputs.json"
      , "for_osaka/cancun/eip4844_blobs/point_evaluation_precompile/valid_inputs.json"
      , "for_osaka/cancun/eip4844_blobs/point_evaluation_precompile_gas/"
      , "for_osaka/cancun/eip6780_selfdestruct/dynamic_create2_selfdestruct_collision/dynamic_create2_selfdestruct_collision_multi_tx.json"
      , "for_osaka/cancun/eip6780_selfdestruct/dynamic_create2_selfdestruct_collision/dynamic_create2_selfdestruct_collision_two_different_transactions.json"
      , "for_osaka/cancun/eip6780_selfdestruct/selfdestruct/create_multiple_contracts_destroy_one_then_destroy_other_next_tx.json"
      , "for_osaka/cancun/eip6780_selfdestruct/selfdestruct/recreate_self_destructed_contract_different_txs.json"
      , "for_osaka/cancun/eip6780_selfdestruct/selfdestruct/selfdestruct_created_same_block_different_tx.json"
      , "for_osaka/cancun/eip6780_selfdestruct/selfdestruct_finalization/recreate_in_later_block.json"
      , "for_osaka/constantinople/eip1014_create2/deterministic_deployment/"
      , "for_osaka/frontier/eip2681_limit_account_nonce/nonce_reaching_max/set_code_self_authorization_reaching_nonce_max.json"
      , "for_osaka/frontier/examples/"
      , "for_osaka/frontier/precompiles/precompiles/precompile_as_coinbase.json"
      , "for_osaka/frontier/scenarios/"
      , "for_osaka/frontier/validation/header/"
      , "for_osaka/frontier/validation/transaction/bad_v_r_s.json"
      , "for_osaka/frontier/validation/transaction/tx_gas_allowance_after_larger_tx.json"
      , "for_osaka/frontier/validation/transaction/tx_gas_limit.json"
      , "for_osaka/frontier/validation/transaction/tx_invalid_first_in_block.json"
      , "for_osaka/frontier/validation/transaction/tx_max_nonce.json"
      , "for_osaka/frontier/validation/transaction/unrecoverable_signature.json"
      , "for_osaka/london/eip1559_fee_market_change/tx_type/invalid_chain_id.json"
      , "for_osaka/london/validation/"
      , "for_osaka/mpt/account_trie_structure/account_deleted_and_recreated_same_block.json"
      , "for_osaka/mpt/account_trie_structure/code_hash_flip_with_account_shape_change.json"
      , "for_osaka/mpt/account_trie_structure/delete_and_update_survivor_same_block.json"
      , "for_osaka/mpt/account_trie_structure/delete_resurrect_delete_across_blocks.json"
      , "for_osaka/mpt/account_trie_structure/insert_splits_extension_above_deep_branch_across_blocks.json"
      , "for_osaka/mpt/account_trie_structure/mass_delete_sixteen_to_one.json"
      , "for_osaka/mpt/account_trie_structure/storage_root_flip_with_account_shape_change.json"
      , "for_osaka/mpt/index_trie_structure/"
      , "for_osaka/mpt/storage_trie_structure/branch_rebuilt_with_other_child_across_blocks.json"
      , "for_osaka/mpt/storage_trie_structure/delete_around_inline_leaves.json"
      , "for_osaka/mpt/storage_trie_structure/delete_from_block_built_trie.json"
      , "for_osaka/mpt/storage_trie_structure/delete_inline_leaf_survivor_stays_inline.json"
      , "for_osaka/mpt/storage_trie_structure/delete_sibling_and_update_survivor_same_block.json"
      , "for_osaka/mpt/storage_trie_structure/delete_then_reinsert_same_block.json"
      , "for_osaka/mpt/storage_trie_structure/emptied_trie_refilled_across_blocks.json"
      , "for_osaka/mpt/storage_trie_structure/insert_before_deep_branch_across_blocks.json"
      , "for_osaka/mpt/storage_trie_structure/insert_full_branch_across_blocks.json"
      , "for_osaka/mpt/storage_trie_structure/insert_then_delete_beside_real_change.json"
      , "for_osaka/mpt/storage_trie_structure/insert_then_delete_same_block.json"
      , "for_osaka/mpt/storage_trie_structure/one_to_sixteen_into_committed_leaf.json"
      , "for_osaka/mpt/storage_trie_structure/replace_child_within_branch_slot.json"
      , "for_osaka/mpt/storage_trie_structure/restructure_two_disjoint_paths_same_block.json"
      , "for_osaka/mpt/storage_trie_structure/shared_node_deleted_in_one_trie.json"
      , "for_osaka/mpt/storage_trie_structure/two_shape_changes_at_different_depths.json"
      , "for_osaka/mpt/storage_trie_structure/two_storage_tries_reshaped_same_block.json"
      , "for_osaka/mpt/storage_trie_structure/update_inline_leaf.json"
      , "for_osaka/mpt/withdrawals_trie_structure/"
      , "for_osaka/osaka/eip7594_peerdas/max_blob_per_tx/invalid_max_blobs_per_tx.json"
      , "for_osaka/osaka/eip7825_transaction_gas_limit_cap/eip_mainnet/tx_gas_limit_cap_exceeded.json"
      , "for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/tx_gas_larger_than_block_gas_limit.json"
      , "for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/tx_gas_limit_cap_authorized_tx.json"
      , "for_osaka/osaka/eip7934_block_rlp_limit/"
      , "for_osaka/osaka/eip7951_p256verify_precompiles/"
      , "for_osaka/paris/"
      , "for_osaka/ported_static/stCreateTest/create_transaction_high_nonce/"
      , "for_osaka/ported_static/stEIP1559/low_fee_cap/"
      , "for_osaka/ported_static/stEIP1559/low_gas_price_old_types/"
      , "for_osaka/ported_static/stEIP1559/tip_too_high/"
      , "for_osaka/ported_static/stEIP1559/transaction_intinsic_bug_paris/"
      , "for_osaka/ported_static/stEIP3607/transaction_colliding_with_non_empty_account_calls/"
      , "for_osaka/ported_static/stEIP3607/transaction_colliding_with_non_empty_account_calls_itself/"
      , "for_osaka/ported_static/stEIP3607/transaction_colliding_with_non_empty_account_init_paris/"
      , "for_osaka/ported_static/stEIP3607/transaction_colliding_with_non_empty_account_send_paris/"
      , "for_osaka/ported_static/stEIP4844_blobtransactions/create_blobhash_tx/"
      , "for_osaka/ported_static/stEIP4844_blobtransactions/empty_blobhash_list/"
      , "for_osaka/ported_static/stEIP4844_blobtransactions/wrong_blobhash_version/"
      , "for_osaka/ported_static/stExample/invalid_tr/"
      , "for_osaka/ported_static/stSpecialTest/failed_tx_xcf416c53_paris/"
      , "for_osaka/ported_static/stTransactionTest/high_gas_price_paris/"
      , "for_osaka/ported_static/stTransactionTest/no_src_account/"
      , "for_osaka/ported_static/stTransactionTest/no_src_account1559/"
      , "for_osaka/ported_static/stTransactionTest/no_src_account_create/"
      , "for_osaka/ported_static/stTransactionTest/no_src_account_create1559/"
      , "for_osaka/prague/eip2537_bls_12_381_precompiles/"
      , "for_osaka/prague/eip2935_historical_block_hashes_from_state/block_hashes/block_hashes_call_opcodes.json"
      , "for_osaka/prague/eip2935_historical_block_hashes_from_state/block_hashes/block_hashes_history.json"
      , "for_osaka/prague/eip6110_deposits/deposits/deposit_high_count.json"
      , "for_osaka/prague/eip6110_deposits/deposits/deposit_negative.json"
      , "for_osaka/prague/eip6110_deposits/modified_contract/invalid_layout.json"
      , "for_osaka/prague/eip6110_deposits/modified_contract/invalid_layout_with_swapped_decodable_offsets.json"
      , "for_osaka/prague/eip6110_deposits/modified_contract/invalid_log_length.json"
      , "for_osaka/prague/eip7002_el_triggerable_withdrawals/modified_withdrawal_contract/system_contract_errors.json"
      , "for_osaka/prague/eip7002_el_triggerable_withdrawals/withdrawal_requests/"
      , "for_osaka/prague/eip7002_el_triggerable_withdrawals/withdrawal_requests_out_of_gas/"
      , "for_osaka/prague/eip7251_consolidations/consolidations/"
      , "for_osaka/prague/eip7251_consolidations/consolidations_out_of_gas/"
      , "for_osaka/prague/eip7251_consolidations/modified_consolidation_contract/system_contract_errors.json"
      , "for_osaka/prague/eip7623_increase_calldata_cost/block_gas_limit/"
      , "for_osaka/prague/eip7685_general_purpose_el_requests/"
      , "for_osaka/prague/eip7702_set_code_tx/gas/tx_gas_limit_after_existing_authority_refund.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/authorization_reusing_nonce.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/contract_create.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_and_set.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_and_set_preserves_storage.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_failing_tx.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_preserves_storage.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_storage_readable_in_later_tx.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/empty_authorization_list.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/eoa_tx_after_set_code.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_chain_delegating_set_code.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/invalid_transaction_after_authorization.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/nonce_overflow_after_first_authorization.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/reset_code.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/self_sponsored_set_code.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_from_account_with_non_delegating_code.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_multiple_valid_authorization_tuples_same_signer_increasing_nonce.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_multiple_valid_authorization_tuples_same_signer_increasing_nonce_self_sponsored.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_log.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_non_empty_storage_non_zero_nonce.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_precompile_not_enough_gas_for_precompile_execution.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_sstore_then_sload.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_transaction_fee_validations.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/call_pointer_to_created_from_create_after_oog_call_again.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/call_to_precompile_in_pointer_context.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/contract_storage_to_pointer_with_storage.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/delegation_replacement_call_previous_contract.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/double_auth.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/gas_diff_pointer_vs_direct_call.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_call_followed_by_direct_call.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_contract_pointer_loop.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_measurements.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_normal.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_reentry.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_resets_an_empty_code_account_with_storage.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_reverts.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_to_pointer.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_to_precompile.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_to_static.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/pointer_to_static_reentry.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/precompile_call_from_delegated_frame.json"
      , "for_osaka/prague/eip7702_set_code_tx/set_code_txs_2/static_to_pointer.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/balance_within_block.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/large_amount.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/many_withdrawals.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/multiple_withdrawals_same_address.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/no_evm_execution.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/use_value_in_contract.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/use_value_in_tx.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/withdrawals_root.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/withdrawing_to_precompiles.json"
      , "for_osaka/shanghai/eip4895_withdrawals/withdrawals/zero_amount.json"
      , "for_osaka/spurious_dragon/eip155_simple_replay_attack_protection/"
      ]
    pendingVariants :: Map FilePath [Text]
    pendingVariants = Map.fromList
      [ ("for_osaka/berlin/eip2929_gas_cost_increases/call/call_precompile_range_boundaries.json",
        [ "address_0x0000000000000000000000000000000000000011"
        , "address_0x0000000000000000000000000000000000000100" ])
      , ("for_osaka/berlin/eip2930_access_list/acl/transaction_intrinsic_gas_cost.json",
        [ "not_enough_gas" ])
      , ("for_osaka/berlin/eip2930_access_list/tx_intrinsic_gas/tx_intrinsic_gas.json",
        [ "below_standard_cost", "below_calldata_floor" ])
      , ("for_osaka/byzantium/eip214_staticcall/staticcall/staticcall_call_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-zero_value" ])
      , ("for_osaka/byzantium/eip214_staticcall/staticcall/staticcall_call_to_precompile_from_contract_init.json",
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
      , ("for_osaka/byzantium/eip214_staticcall/staticcall/staticcall_nested_call_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-zero_value" ])
      , ("for_osaka/byzantium/eip214_staticcall/staticcall/staticcall_reentrant_call_to_precompile.json",
        [ "precompile_0x000000000000000000000000000000000000000a-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000b-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000c-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000d-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000e-blockchain_test_from_state_test-zero_value"
        , "precompile_0x000000000000000000000000000000000000000f-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000010-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000011-blockchain_test_from_state_test-zero_value"
        , "precompile_0x0000000000000000000000000000000000000100-blockchain_test_from_state_test-zero_value" ])
      , ("for_osaka/cancun/eip4844_blobs/blob_txs/valid_blob_tx_combinations.json",
        [ "blobs_per_tx_(1,1)", "blobs_per_tx_(1,2)", "blobs_per_tx_(1,3)"
        , "blobs_per_tx_(1,4)", "blobs_per_tx_(1,5)", "blobs_per_tx_(1,6)"
        , "blobs_per_tx_(2,1)", "blobs_per_tx_(2,2)", "blobs_per_tx_(2,3)"
        , "blobs_per_tx_(2,4)", "blobs_per_tx_(2,5)", "blobs_per_tx_(2,6)"
        , "blobs_per_tx_(3,1)", "blobs_per_tx_(3,2)", "blobs_per_tx_(3,3)"
        , "blobs_per_tx_(3,4)", "blobs_per_tx_(3,5)", "blobs_per_tx_(3,6)"
        , "blobs_per_tx_(4,1)", "blobs_per_tx_(4,2)", "blobs_per_tx_(4,3)"
        , "blobs_per_tx_(4,4)", "blobs_per_tx_(4,5)", "blobs_per_tx_(5,1)"
        , "blobs_per_tx_(5,2)", "blobs_per_tx_(5,3)", "blobs_per_tx_(5,4)"
        , "blobs_per_tx_(6,1)", "blobs_per_tx_(6,2)", "blobs_per_tx_(6,3)"
        , "blobs_per_tx_(1,1,1)", "blobs_per_tx_(1,1,2)", "blobs_per_tx_(1,1,3)"
        , "blobs_per_tx_(1,1,4)", "blobs_per_tx_(1,1,5)", "blobs_per_tx_(1,1,6)"
        , "blobs_per_tx_(1,2,2)", "blobs_per_tx_(1,2,3)", "blobs_per_tx_(1,2,4)"
        , "blobs_per_tx_(1,2,5)", "blobs_per_tx_(1,2,6)", "blobs_per_tx_(1,3,3)"
        , "blobs_per_tx_(1,3,4)", "blobs_per_tx_(1,3,5)", "blobs_per_tx_(1,4,4)"
        , "blobs_per_tx_(2,1,1)", "blobs_per_tx_(2,2,1)", "blobs_per_tx_(2,2,2)"
        , "blobs_per_tx_(2,2,3)", "blobs_per_tx_(2,2,4)", "blobs_per_tx_(2,2,5)"
        , "blobs_per_tx_(2,3,3)", "blobs_per_tx_(2,3,4)", "blobs_per_tx_(3,1,1)"
        , "blobs_per_tx_(3,2,1)", "blobs_per_tx_(3,2,2)", "blobs_per_tx_(3,3,1)"
        , "blobs_per_tx_(3,3,2)", "blobs_per_tx_(3,3,3)", "blobs_per_tx_(4,1,1)"
        , "blobs_per_tx_(4,2,1)", "blobs_per_tx_(4,2,2)", "blobs_per_tx_(4,3,1)"
        , "blobs_per_tx_(4,3,2)", "blobs_per_tx_(4,4,1)", "blobs_per_tx_(5,1,1)"
        , "blobs_per_tx_(5,2,1)", "blobs_per_tx_(5,2,2)", "blobs_per_tx_(5,3,1)"
        , "blobs_per_tx_(6,1,1)", "blobs_per_tx_(6,2,1)", "blobs_per_tx_(1,1,1,1)"
        , "blobs_per_tx_(1,1,1,2)", "blobs_per_tx_(1,1,1,3)", "blobs_per_tx_(1,1,1,4)"
        , "blobs_per_tx_(1,1,1,5)", "blobs_per_tx_(1,1,1,6)", "blobs_per_tx_(1,1,2,2)"
        , "blobs_per_tx_(1,1,2,3)", "blobs_per_tx_(1,1,2,4)", "blobs_per_tx_(1,1,2,5)"
        , "blobs_per_tx_(1,1,3,3)", "blobs_per_tx_(1,1,3,4)", "blobs_per_tx_(1,2,2,2)"
        , "blobs_per_tx_(1,2,2,3)", "blobs_per_tx_(1,2,2,4)", "blobs_per_tx_(1,2,3,3)"
        , "blobs_per_tx_(2,1,1,1)", "blobs_per_tx_(2,2,1,1)", "blobs_per_tx_(2,2,2,1)"
        , "blobs_per_tx_(2,2,2,2)", "blobs_per_tx_(2,2,2,3)", "blobs_per_tx_(3,1,1,1)"
        , "blobs_per_tx_(3,2,1,1)", "blobs_per_tx_(3,2,2,1)", "blobs_per_tx_(3,2,2,2)"
        , "blobs_per_tx_(3,3,1,1)", "blobs_per_tx_(3,3,2,1)", "blobs_per_tx_(4,1,1,1)"
        , "blobs_per_tx_(4,2,1,1)", "blobs_per_tx_(4,2,2,1)", "blobs_per_tx_(4,3,1,1)"
        , "blobs_per_tx_(5,1,1,1)", "blobs_per_tx_(5,2,1,1)", "blobs_per_tx_(6,1,1,1)"
        , "blobs_per_tx_(1,1,1,1,1)", "blobs_per_tx_(1,1,1,1,2)"
        , "blobs_per_tx_(1,1,1,1,3)", "blobs_per_tx_(1,1,1,1,4)"
        , "blobs_per_tx_(1,1,1,1,5)", "blobs_per_tx_(1,1,1,2,2)"
        , "blobs_per_tx_(1,1,1,2,3)", "blobs_per_tx_(1,1,1,2,4)"
        , "blobs_per_tx_(1,1,1,3,3)", "blobs_per_tx_(1,1,2,2,2)"
        , "blobs_per_tx_(1,1,2,2,3)", "blobs_per_tx_(1,2,2,2,2)"
        , "blobs_per_tx_(2,1,1,1,1)", "blobs_per_tx_(2,2,1,1,1)"
        , "blobs_per_tx_(2,2,2,1,1)", "blobs_per_tx_(2,2,2,2,1)"
        , "blobs_per_tx_(3,1,1,1,1)", "blobs_per_tx_(3,2,1,1,1)"
        , "blobs_per_tx_(3,2,2,1,1)", "blobs_per_tx_(3,3,1,1,1)"
        , "blobs_per_tx_(4,1,1,1,1)", "blobs_per_tx_(4,2,1,1,1)"
        , "blobs_per_tx_(5,1,1,1,1)", "blobs_per_tx_(1,1,1,1,1,1)"
        , "blobs_per_tx_(1,1,1,1,1,2)", "blobs_per_tx_(1,1,1,1,1,3)"
        , "blobs_per_tx_(1,1,1,1,1,4)", "blobs_per_tx_(1,1,1,1,2,2)"
        , "blobs_per_tx_(1,1,1,1,2,3)", "blobs_per_tx_(1,1,1,2,2,2)"
        , "blobs_per_tx_(2,1,1,1,1,1)", "blobs_per_tx_(2,2,1,1,1,1)"
        , "blobs_per_tx_(2,2,2,1,1,1)", "blobs_per_tx_(3,1,1,1,1,1)"
        , "blobs_per_tx_(3,2,1,1,1,1)", "blobs_per_tx_(4,1,1,1,1,1)"
        , "blobs_per_tx_(1,1,1,1,1,1,1)", "blobs_per_tx_(1,1,1,1,1,1,2)"
        , "blobs_per_tx_(1,1,1,1,1,1,3)", "blobs_per_tx_(1,1,1,1,1,2,2)"
        , "blobs_per_tx_(2,1,1,1,1,1,1)", "blobs_per_tx_(2,2,1,1,1,1,1)"
        , "blobs_per_tx_(3,1,1,1,1,1,1)", "blobs_per_tx_(1,1,1,1,1,1,1,1)"
        , "blobs_per_tx_(1,1,1,1,1,1,1,2)", "blobs_per_tx_(2,1,1,1,1,1,1,1)"
        , "blobs_per_tx_(1,1,1,1,1,1,1,1,1)" ])
      , ("for_osaka/cancun/eip4844_blobs/excess_blob_gas/correct_excess_blob_gas_calculation.json",
        [ "parent_blobs_1", "parent_blobs_2", "parent_blobs_3", "parent_blobs_4"
        , "parent_blobs_5", "parent_blobs_6", "parent_blobs_7", "parent_blobs_8"
        , "parent_blobs_9" ])
      , ("for_osaka/cancun/eip4844_blobs/point_evaluation_precompile/tx_entry_point.json",
        [ "-correct_proof-extra_gas]" ])
      , ("for_osaka/frontier/opcodes/blockhash/genesis_hash_available.json",
        [ "one_empty_block", "256_empty_blocks", "one_block_with_tx" ])
      , ("for_osaka/frontier/precompiles/precompiles/precompiles.json",
        [ "address_0x000000000000000000000000000000000000000a"
        , "address_0x000000000000000000000000000000000000000b"
        , "address_0x000000000000000000000000000000000000000c"
        , "address_0x000000000000000000000000000000000000000d"
        , "address_0x000000000000000000000000000000000000000e"
        , "address_0x000000000000000000000000000000000000000f"
        , "address_0x0000000000000000000000000000000000000010"
        , "address_0x0000000000000000000000000000000000000011"
        , "address_0x0000000000000000000000000000000000000100" ])
      , ("for_osaka/frontier/validation/transaction/sender_balance.json",
        [ "-balance_diff_-" ])
      , ("for_osaka/frontier/validation/transaction/tx_nonce.json",
        [ "nonce_diff_1", "-nonce_diff_-" ])
      , ("for_osaka/istanbul/eip1344_chainid/chainid/chainid.json",
        [ "typed_transaction_4" ])
      , ("for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/transaction_gas_limit_cap.json",
        [ "tx_gas_limit_cap_exceeds_maximum0", "tx_gas_limit_cap_exceeds_maximum1"
        , "tx_gas_limit_cap_exceeds_maximum2", "tx_gas_limit_cap_exceeds_maximum3"
        , "tx_gas_limit_cap_exceeds_maximum4" ])
      , ("for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/tx_gas_limit_cap_access_list_with_diff_addr.json",
        [ "exceed_tx_gas_limit_True" ])
      , ("for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/tx_gas_limit_cap_access_list_with_diff_keys.json",
        [ "exceed_tx_gas_limit_True" ])
      , ("for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/tx_gas_limit_cap_contract_creation.json",
        [ "tx_gas_limit_cap_exceeds_maximum" ])
      , ("for_osaka/osaka/eip7825_transaction_gas_limit_cap/tx_gas_limit/tx_gas_limit_cap_full_calldata.json",
        [ "exceed_tx_gas_limit_True" ])
      , ("for_osaka/ported_static/stEIP1559/low_gas_limit/low_gas_limit.json",
        [ "g0", "g3" ])
      , ("for_osaka/ported_static/stEIP1559/out_of_funds/out_of_funds.json",
        [ "g0", "v1" ])
      , ("for_osaka/ported_static/stEIP1559/out_of_funds_old_types/out_of_funds_old_types.json",
        [ "g0", "v1" ])
      , ("for_osaka/ported_static/stEIP1559/val_causes_oof/val_causes_oof.json",
        [ "g2", "g0-v1" ])
      , ("for_osaka/ported_static/stEIP3860_limitmeterinitcode/creation_tx_init_code_size_limit/creation_tx_init_code_size_limit.json",
        [ "invalid" ])
      , ("for_osaka/ported_static/stPreCompiledContracts/precomps_eip2929_cancun/precomps_eip2929_cancun.json",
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
      , ("for_osaka/ported_static/stSpecialTest/eoa_empty_paris/origin_empty_paris.json",
        [ "gas_limit_reduction_0-tx_value_100" ])
      , ("for_osaka/prague/eip6110_deposits/deposits/deposit.json",
        [ "multiple_deposit_from_same_eoa", "multiple_deposit_from_different_eoa"
        , "single_deposit_from_contract_between_eoa_deposits"
        , "single_deposit_from_eoa_between_contract_deposits"
        , "single_deposit_from_contract_single_deposit_from_eoa"
        , "single_deposit_from_eoa_single_deposit_from_contract"
        , "multiple_deposits_from_eoa_minimum_plus_one_minimum_minus_one" ])
      , ("for_osaka/prague/eip6110_deposits/deposits_out_of_gas/deposit_out_of_gas.json",
        [ "multiple_deposit_from_same_eoa_last_oog"
        , "multiple_deposit_from_same_eoa_first_oog" ])
      , ("for_osaka/prague/eip7002_el_triggerable_withdrawals/modified_withdrawal_contract/extra_withdrawals.json",
        [ "empty_request_list", "15_withdrawal_requests", "16_withdrawal_requests"
        , "17_withdrawal_requests", "18_withdrawal_requests" ])
      , ("for_osaka/prague/eip7251_consolidations/modified_consolidation_contract/extra_consolidations.json",
        [ "empty_request_list", "2_consolidation_requests", "3_consolidation_requests"
        , "4_consolidation_requests", "5_consolidation_requests" ])
      , ("for_osaka/prague/eip7623_increase_calldata_cost/refunds/gas_refunds_from_data_floor.json",
        [ "refund_type_RefundType.AUTHORIZATION_EXISTING_AUTHORITY"
        , "refund_type_RefundType.STORAGE_CLEAR|AUTHORIZATION_EXISTING_AUTHORITY" ])
      , ("for_osaka/prague/eip7623_increase_calldata_cost/transaction_validity/transaction_validity_type_0.json",
        [ "insufficient_gas" ])
      , ("for_osaka/prague/eip7623_increase_calldata_cost/transaction_validity/transaction_validity_type_1_type_2.json",
        [ "insufficient_gas" ])
      , ("for_osaka/prague/eip7623_increase_calldata_cost/transaction_validity/transaction_validity_type_3.json",
        [ "insufficient_gas" ])
      , ("for_osaka/prague/eip7623_increase_calldata_cost/transaction_validity/transaction_validity_type_4.json",
        [ "insufficient_gas" ])
      , ("for_osaka/prague/eip7702_set_code_tx/gas/account_warming.json",
        [ "single_valid_authorization_eoa_authority"
        , "multiple_valid_authorizations_eoa_authority"
        , "multiple_valid_authorizations_single_signer"
        , "single_valid_re_authorization_eoa_authority"
        , "multiple_authorizations_eoa_then_contract_authority"
        , "single_valid_authorization_eoa_self_sponsored_authority"
        , "multiple_valid_authorizations_eoa_self_sponsored_authority"
        , "single_invalid_authorization_eoa_authority_multiple_signers_1"
        , "single_invalid_authorization_eoa_authority_multiple_signers_2"
        , "multiple_authorizations_eoa_self_sponsored_then_contract_authority" ])
      , ("for_osaka/prague/eip7702_set_code_tx/gas/gas_cost.json",
        [ "many_valid_authorizations_single_signer"
        , "single_valid_authorization_eoa_authority"
        , "multiple_valid_authorizations_eoa_authority"
        , "multiple_valid_authorizations_single_signer"
        , "single_valid_re_authorization_eoa_authority"
        , "multiple_authorizations_eoa_then_contract_authority"
        , "single_valid_authorization_eoa_self_sponsored_authority"
        , "multiple_valid_authorizations_eoa_self_sponsored_authority"
        , "single_invalid_authorization_eoa_authority_multiple_signers_1"
        , "single_invalid_authorization_eoa_authority_multiple_signers_2"
        , "multiple_authorizations_eoa_self_sponsored_then_contract_authority" ])
      , ("for_osaka/prague/eip7702_set_code_tx/gas/intrinsic_gas_cost.json",
        [ "valid_False", "many_valid_authorizations_single_signer"
        , "single_valid_authorization_eoa_authority"
        , "multiple_valid_authorizations_eoa_authority"
        , "multiple_valid_authorizations_single_signer"
        , "single_valid_re_authorization_eoa_authority"
        , "multiple_authorizations_eoa_then_contract_authority"
        , "single_valid_authorization_eoa_self_sponsored_authority"
        , "multiple_valid_authorizations_eoa_self_sponsored_authority"
        , "single_invalid_authorization_eoa_authority_multiple_signers_1"
        , "single_invalid_authorization_eoa_authority_multiple_signers_2"
        , "multiple_authorizations_eoa_self_sponsored_then_contract_authority" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing.json",
        [ "-self_sponsored]", "-delegated_account-" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/delegation_clearing_tx_to.json",
        [ "-self_sponsored]", "-delegated_account-" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_self_delegating_set_code.json",
        [ "self_sponsored_tx", "one_wei_balance_authority" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_self_set_code.json",
        [ "balance_1" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/ext_code_on_set_code.json",
        [ "balance_1" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/many_delegations.json",
        [ "non_empty_balance" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/nonce_validity.json",
        [ "nonce=2**64-2" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/self_code_on_set_code.json",
        [ "balance_1" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_destruct.json",
        [ "balance_1" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_self_destructing_account_deployed_in_same_tx.json",
        [ "balance_1" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_sstore.json",
        [ "self_sponsored_tx", "one_wei_balance_authority" ])
      , ("for_osaka/prague/eip7702_set_code_tx/set_code_txs/set_code_to_system_contract.json",
        [ "system_contract_0x00000000219ab540356cbb839cbe05303d7705fa"
        , "system_contract_0x000f3df6d732807ef1319fb7b8bb8522d0beac02" ])
      , ("for_osaka/shanghai/eip3860_initcode/initcode/contract_creating_tx.json",
        [ "initcode_name_over_limit_ones", "initcode_name_over_limit_zeros" ])
      , ("for_osaka/shanghai/eip3860_initcode/initcode/gas_usage.json",
        [ "gas_test_case_too_little_intrinsic_gas" ])
      , ("for_osaka/spurious_dragon/eip161_state_trie_clearing/touched_account_emptiness/extcodehash_after_precompile_touch.json",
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
        fromBlockchainCase bc
  pure (Map.mapWithKey check names)

runCase :: Either String Case -> Assertion
runCase = either assertFailure (runApp . runVMTest EVM.Fetch.noRpcConcreteFetcher)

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

runVMTest :: App m => EVM.Fetch.Fetcher Concrete m -> Case -> m ()
runVMTest fetcher x = do
  vm0 <- liftIO $ vmForCase x
  result <- EVM.Stepper.interpret fetcher vm0 EVM.Stepper.runFully
  writeTrace result
  -- Each supported fixture has one transaction, so its billed gas is the block total.
  liftIO $ do
    assertEqual "execution gas burned"
      (into @Integer vm0.state.gas - into result.state.gas)
      (into result.burned - into vm0.burned)
    let intrinsic = x.vmOpts.gaslimit - x.vmOpts.gas
        gross = intrinsic + (result.burned - vm0.burned)
        refund = min (gross `div` 5) (sum (map snd result.tx.subState.refunds))
    assertEqual "block header gasUsed" x.expectedGasUsed (max result.tx.txdataFloorGas (gross - refund))
  -- Apply EIP-4895 withdrawals after transaction execution
  let resultWithWithdrawals = applyWithdrawals x.caseWithdrawals result
  liftIO $ forM_ (checkExpectation x resultWithWithdrawals) assertFailure

-- | Apply EIP-4895 withdrawals to VM state
-- Withdrawals credit balance to addresses (amount is in Gwei, multiply by 10^9 for Wei)
applyWithdrawals :: [Withdrawal] -> VM Concrete -> VM Concrete
applyWithdrawals ws vm = foldl applyWithdrawal vm ws
  where
    applyWithdrawal :: VM Concrete -> Withdrawal -> VM Concrete
    applyWithdrawal vm' (Withdrawal addr amount) =
      let weiAmount = Lit (amount * 1000000000)  -- Gwei to Wei
          addrExpr = LitAddr addr
          contracts' = Map.alter (creditBalance weiAmount) addrExpr vm'.env.contracts
      in vm' { env = vm'.env { contracts = contracts' } }

    creditBalance :: Expr EWord -> Maybe Contract -> Maybe Contract
    creditBalance weiAmount Nothing =
      -- Create new account with just the withdrawal balance
      Just $ (EVM.initialContract (RuntimeCode (ConcreteRuntimeCode "")))
        { balance = weiAmount }
    creditBalance (Lit weiAmount) (Just c) =
      -- Add to existing balance
      Just $ c { balance = Lit (forceLit c.balance + weiAmount) }
    creditBalance _ (Just c) = Just c  -- shouldn't happen in concrete execution

-- As before, treat a missing account as an empty account. Report the
-- first mismatch rather than printing every deployed contract's bytecode.
checkExpectation :: Case -> VM Concrete -> Maybe String
checkExpectation x vm = listToMaybe
  [ "Post-state mismatch at " <> show addr <> ": " <> unwords differences
  | addr <- Map.keys (Map.union expected actual)
  , let want = Map.findWithDefault emptyAccount addr expected
        got = Map.findWithDefault emptyAccount addr actual
        differences = concat
          [ ["balance expected " <> show want.balance <> ", got " <> show got.balance | want.balance /= got.balance]
          , ["nonce expected " <> show want.nonce <> ", got " <> show got.nonce | want.nonce /= got.nonce]
          , ["code" | want.code /= got.code]
          , ["storage" | want.storage /= got.storage]
          ]
  , not (null differences)
  ]
  where
    expected = x.testExpectation
    actual = fmap (asBCContract . clearZeroStorage) $ forceConcreteAddrs vm.env.contracts
    emptyAccount = asBCContract $ EVM.initialContract (RuntimeCode (ConcreteRuntimeCode ""))

fromConcrete :: Expr Storage -> Map W256 W256
fromConcrete (ConcreteStore s) = s
fromConcrete s = internalError $ "unexpected abstract store: " <> show s

clearZeroStorage :: Contract -> Contract
clearZeroStorage c = case c.storage of
  ConcreteStore m -> let store = Map.filter (/= 0) m
                     in set #storage (ConcreteStore store) c
  _ -> internalError "Internal Error: unexpected abstract store"

instance FromJSON BlockchainCase where
  parseJSON = JSON.withObject "Blockchain test case" $ \v -> do
    config <- v .: "config"
    BlockchainCase
      <$> v .: "blocks"
      <*> parseContracts Pre v
      <*> parseContracts Post v
      <*> v .: "network"
      <*> (config .: "chainid" >>= quantity)
      <*> (config .: "blobSchedule" >>= traverse parseSchedule)
    where
      parseSchedule s = Blob.BlobSchedule
        <$> (s .: "target" >>= quantity)
        <*> (s .: "max" >>= quantity)
        <*> (s .: "baseFeeUpdateFraction" >>= quantity)

instance FromJSON Withdrawal where
  parseJSON (JSON.Object v) = do
    addr   <- addrField v "address"
    amount <- wordField v "amount"
    pure $ Withdrawal addr amount
  parseJSON invalid =
    JSON.typeMismatch "Withdrawal" invalid

instance FromJSON FixtureBlock where
  parseJSON value@(JSON.Object obj) = obj .:? "expectException" >>= \case
    Just reason -> pure $ ExpectedInvalid reason
    Nothing -> Valid <$> parseJSON value
  parseJSON invalid = JSON.typeMismatch "Fixture block" invalid

instance FromJSON Block where
  parseJSON (JSON.Object v) = do
    v'         <- v .: "blockHeader"
    txs        <- v .: "transactions"
    coinbase   <- addrField v' "coinbase"
    difficulty <- wordField v' "difficulty"
    gasLimit   <- word64Field v' "gasLimit"
    gasUsed    <- word64Field v' "gasUsed"
    number     <- wordField v' "number"
    baseFee    <- fmap read <$> v' .:? "baseFeePerGas"
    timestamp  <- wordField v' "timestamp"
    mixHash    <- wordField v' "mixHash"
    beaconRoot <- fmap read <$> v' .:? "parentBeaconBlockRoot"
    parentHash <- wordField v' "parentHash"
    ws         <- v .:? "withdrawals"
    excessBlobGas <- v' .: "excessBlobGas" >>= quantity
    pure $ Block { coinbase, difficulty, mixHash, gasLimit, gasUsed
                 , baseFee = fromMaybe 0 baseFee, number, timestamp
                 , txs, beaconRoot = fromMaybe 0 beaconRoot
                 , parentHash, excessBlobGas, withdrawals = fromMaybe [] ws
                 }
  parseJSON invalid =
    JSON.typeMismatch "Block" invalid

parseContracts :: Which -> JSON.Object -> JSON.Parser (BlockchainContracts)
parseContracts w v = v .: which >>= parseJSON
  where which = case w of
          Pre  -> "pre"
          Post -> "postState"

fromBlockchainCase :: BlockchainCase -> Either String Case
fromBlockchainCase bc = case bc.blocks of
  [Valid block] -> case block.txs of
    [tx] -> prepare bc block tx
    [] -> Left "Unsupported empty block"
    _ -> Left "Unsupported multi-transaction block"
  _ | reason : _ <- [r | ExpectedInvalid r <- bc.blocks] ->
        Left $ "Unsupported expected-invalid block: " <> reason
    | otherwise -> Left "Unsupported multi-block fixture"

prepare :: BlockchainCase -> Block -> Transaction -> Either String Case
prepare bc block tx = do
  let network = bc.network
  schedule <- maybe (Left $ "Missing blob schedule for " <> Text.unpack network) Right $
    Map.lookup network bc.blobSchedules
  blobPrice <- Blob.blobBaseFee schedule block.excessBlobGas
  let accounts = Map.mapKeys LitAddr $ Map.map makeContract bc.pre
      context = TxContext
        { chainId = bc.chainId
        , schedule = feeSchedule
        , maxCodeSize = 24576
        , baseFee = block.baseFee
        , blobPrice
        , gasAvailable = block.gasLimit
        , blobGasAvailable = Blob.gasPerBlob * schedule.maxBlobs
        }
      opts = defaultVMOpts
        { baseFee = Lit context.baseFee
        , blobBaseFee = Lit blobPrice
        , chainId = context.chainId
        , blockGaslimit = block.gasLimit
        , number = Lit block.number
        , timestamp = Lit block.timestamp
        , coinbase = LitAddr block.coinbase
        , prevRandao = Lit block.mixHash
        , maxCodeSize = context.maxCodeSize
        , beaconRoot = block.beaconRoot
        , parentHash = block.parentHash
        }
  checked <- first show $ validateTransaction context accounts tx
  pure $ Case (transactionOptions checked accounts opts) checked accounts block.gasUsed bc.post block.withdrawals

vmForCase :: Case -> IO (VM Concrete)
vmForCase x = do
  vm <- stToIO $ makeVm x.vmOpts
  pure $ initCheckedTx x.checkedTx $ setEIP2935Storage x.vmOpts $ setEIP4788Storage x.vmOpts $
    set (#env % #contracts) x.checkContracts vm

forceConcreteAddrs :: Map (Expr EAddr) Contract -> Map Addr Contract
forceConcreteAddrs cs = Map.mapKeys
      (fromMaybe (internalError "Internal Error: unexpected symbolic address") . maybeLitAddrSimp)
      cs

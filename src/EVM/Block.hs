-- | Execute canonical blocks against a concrete world. Invalid blocks
-- never return a new chain; a failed message still produces a receipt.
module EVM.Block
  ( World, Chain(..), genesis
  , ExecutionBlock(..), Withdrawal(..), decodeBlock
  , BlockError(..), BlockResult(..), applyBlock
  ) where

import Control.Monad (foldM, unless, when)
import Control.Monad.Except (ExceptT, liftEither, runExceptT, throwError)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.ST (stToIO)
import Control.Monad.Trans.Class (lift)
import Data.Bifunctor (first)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Word (Word64)
import Optics.Core

import EVM (accountEmpty, gasSettlement, codeEmpty, defaultVMOpts, makeVm)
import EVM.Blob qualified as Blob
import EVM.Block.Header
import EVM.BlockAccessList qualified as BAL
import EVM.Commitments
import EVM.Effects (App)
import EVM.Fetch (noRpcConcreteFetcher)
import EVM.Requests
import EVM.RLP
import EVM.StateGas qualified as StateGas
import EVM.Stepper qualified as Stepper
import EVM.Transaction
import EVM.Transaction.Decode
import EVM.Types

type World = Map (Expr EAddr) Contract

data Chain = Chain
  { chainId   :: W256
  , tip       :: Header
  , ancestors :: Map W256 W256
  , accounts  :: World
  }

genesis :: W256 -> Header -> World -> Chain
genesis chainId tip accounts =
  let n = fromIntegral tip.number
      ancestors = Map.insert n (headerHash tip) $
        if n == 0 then Map.empty else Map.singleton (n - 1) tip.parentHash
  in Chain{..}

data Withdrawal = Withdrawal Word64 Word64 Addr Word64
  deriving (Eq, Show)

data ExecutionBlock = ExecutionBlock
  { header :: Header
  , transactions :: [Transaction]
  , withdrawals :: [Withdrawal]
  -- The sidecar, when supplied, is checked against execution, never
  -- used to decide which accounts to read or how to change them.
  , suppliedAccessList :: Maybe ByteString
  } deriving Show

data BlockResult = BlockResult
  { chain :: Chain
  , receipts :: [ByteString]
  , requests :: [ByteString]
  , blockAccessList :: ByteString
  }

data BlockError
  = BlockTooLarge
  | BadEncoding String
  | BadHeader HeaderError
  | UnexpectedOmmers
  | BadTransaction Int TxError
  | MissingSystemCode Addr
  | SystemCallFailed Addr EvmError
  | BadDeposit String
  | BadRequests String
  | BadWithdrawalsRoot
  | BadTransactionsRoot
  | BadStateRoot W256 W256
  | BadReceiptsRoot W256 W256
  | BadBloom
  | BadAccessListOrder
  | BadAccessList W256 W256
  | BadAccessListHash W256 W256
  | AccessListLimitExceeded Word64
  | BadGasUsed Word64 Word64
  | BadBlobGasUsed Word64 Word64
  -- Not a protocol rejection. Never accept this for an invalid block.
  | ExecutionFailure String
  deriving Show

decodeBlock :: ByteString -> Either BlockError ExecutionBlock
decodeBlock bytes = do
  first (const BlockTooLarge) (validateBlockSize (BS.length bytes))
  first BadEncoding (decodeRLP bytes) >>= \case
    List [h, List txs, List uncles, List ws] -> do
      unless (null uncles) $ Left UnexpectedOmmers
      -- Distinguish the two possible omissions in a 22-field header.
      case h of
        List fields | [BS lastField] <- drop 21 fields ->
          if BS.length lastField <= 8
            then Left (BadHeader MissingAccessListHash)
            else Left (BadHeader InvalidHeaderFormat)
        _ -> pure ()
      first BadEncoding $ ExecutionBlock <$> decodeHeader h
        <*> traverse decodeTransaction txs <*> traverse withdrawal ws <*> pure Nothing
    _ -> Left (BadEncoding "Expected header, transactions, ommers and withdrawals")
  where
    withdrawal (List [i, v, BS a, amount]) | BS.length a == 20 =
      Withdrawal <$> uint "withdrawal index" i <*> uint "validator index" v
                 <*> pure (fromBE a) <*> uint "withdrawal amount" amount
    withdrawal _ = Left "Malformed withdrawal"
    uint name item = fromIntegral <$> decodeRLPInteger name 8 item

encodeWithdrawal :: Withdrawal -> ByteString
encodeWithdrawal (Withdrawal i validator address amount) =
  rlpList [BS (asBE i), BS (asBE validator), rlpAddrFull address, BS (asBE amount)]

-- Withdrawals follow transactions, before any of the request calls.
creditWithdrawal :: World -> Withdrawal -> World
creditWithdrawal accounts (Withdrawal _ _ addr amount)
  | amount == 0 = accounts
  | otherwise = Map.alter (Just . credit . maybe newAccount id) (LitAddr addr) accounts
  where
    credit :: Contract -> Contract
    credit c = c { balance = Lit (forceLit c.balance + fromIntegral amount * 1000000000) }

data BlockContext = BlockContext
  { options :: VMOpts Concrete
  , ancestors :: Map W256 W256
  , admission :: TxContext
  , expectedAccessListHash :: W256
  }

blockContext :: Blob.BlobSchedule -> Chain -> Header -> Either BlockError BlockContext
blockContext schedule parent header = do
  extension <- first BadHeader $ validateParent schedule parent.tip header
  blobPrice <- first ExecutionFailure $ Blob.blobBaseFee schedule header.excessBlobGas
  let options = defaultVMOpts
        { baseFee = Lit header.baseFeePerGas
        , blobBaseFee = Lit blobPrice
        , chainId = parent.chainId
        , blockGaslimit = header.gasLimit
        , number = Lit (fromIntegral header.number)
        , timestamp = Lit (fromIntegral header.timestamp)
        , slotNumber = Lit (fromIntegral extension.slotNumber)
        , coinbase = LitAddr header.coinbase
        , prevRandao = Lit header.mixHash
        , beaconRoot = header.parentBeaconBlockRoot
        , parentHash = header.parentHash
        }
      admission = TxContext
        { chainId = parent.chainId
        , schedule = options.schedule
        , maxCodeSize = options.maxCodeSize
        , baseFee = header.baseFeePerGas
        , blobPrice
        , gasAvailable = header.gasLimit
        , stateGasAvailable = header.gasLimit
        , blobGasAvailable = Blob.gasPerBlob * schedule.maxBlobs
        }
  pure BlockContext{ancestors = parent.ancestors, expectedAccessListHash = extension.blockAccessListHash, ..}

type Transition m = ExceptT BlockError m

-- Create a fresh frame and warm set for every message. Original storage
-- is the state immediately before this transaction, not block entry.
newVM :: App m => BlockContext -> World -> VMOpts Concrete -> Transition m (VM Concrete)
newVM context accounts options = do
  vm <- liftIO $ stToIO $ makeVm options
  let reset c = c { origStorage = c.storage, tStorage = ConcreteStore mempty } :: Contract
      world = Map.map reset accounts
  pure $ vm & #env % #contracts .~ world
            & #config % #allowCheatCodes .~ False
            & #env % #blockHashes .~ Just context.ancestors
            & #tx % #txReversion .~ world

runMessage :: App m => VM Concrete -> Transition m (VM Concrete)
runMessage vm = do
  result <- lift $ Stepper.interpret noRpcConcreteFetcher vm Stepper.runFully
  -- Reads of missing accounts can install an empty cache entry in hevm.
  -- Neither those nor other touched empty accounts belong in the trie.
  pure $ result & #env % #contracts %~ Map.filter (not . accountEmpty)

-- The final world alone cannot tell us which slots were read, or
-- which addresses were accessed on a path that later failed.
type Accesses = (Set (Expr EAddr), Set (Expr EAddr, W256))

accesses :: VM Concrete -> Accesses
accesses vm = (vm.tx.accountReads, vm.tx.slotReads)

recordIndex :: Monad m => Word64 -> World -> World -> Accesses
            -> BAL.Builder -> Transition m BAL.Builder
recordIndex i before after (addresses, slots) builder =
  liftEither $ first ExecutionFailure $ BAL.recordIndex i before after addresses slots builder

data SystemCall = Checked | Unchecked deriving Eq

systemCall :: App m => BlockContext -> SystemCall -> Addr -> ByteString -> World
           -> Transition m (World, ByteString, Accesses)
systemCall context mode address input accounts = do
  let target = LitAddr address
      contract = Map.findWithDefault newAccount target accounts
      options = context.options
        { contract, address = target
        , caller = LitAddr systemAddress
        , origin = LitAddr systemAddress
        , calldata = (ConcreteBuf input, [])
        , gas = systemTransactionGas
        , stateGas = 16 * StateGas.storageCost
        , gaslimit = systemTransactionGas
        , gasprice = context.admission.baseFee
        }
  when (mode == Checked && codeEmpty contract) $ throwError (MissingSystemCode address)
  vm <- newVM context accounts options
  prepared <- liftIO $ stToIO $ initSystemCall vm
  result <- runMessage prepared
  case result.result of
    Just (VMSuccess (ConcreteBuf output)) -> pure (result.env.contracts, output, accesses result)
    Just (VMFailure err)
      | mode == Unchecked -> pure (accounts, mempty, accesses result)
      | otherwise -> throwError (SystemCallFailed address err)
    _ -> throwError (ExecutionFailure "Incomplete system call")

-- The two lists are accumulated newest first. Logs within one receipt
-- must still be encoded in emission order.
data Body = Body
  { accounts :: !World
  , cumulativeGas :: !Word64
  , executionGas :: !Word64
  , stateGas :: !Word64
  , blobGasUsed :: !Word64
  , receipts :: [ByteString]
  , logs :: [[ConcreteLog]]
  , builder :: !BAL.Builder
  }

processTx :: App m => BlockContext -> Body -> (Int, Transaction) -> Transition m Body
processTx context body (index, tx) = do
  let limits = context.admission
        { gasAvailable = context.admission.gasAvailable - body.executionGas
        , stateGasAvailable = context.admission.stateGasAvailable - body.stateGas
        , blobGasAvailable = context.admission.blobGasAvailable - body.blobGasUsed
        }
  checked <- liftEither $ first (BadTransaction index) $ validateTransaction limits body.accounts tx
  vm <- newVM context body.accounts $ transactionOptions checked body.accounts context.options
  prepared <- liftIO $ stToIO $ initCheckedTx checked vm
  result <- runMessage prepared
  success <- case result.result of
    Just VMSuccess{} -> pure True
    Just VMFailure{} -> pure False
    _ -> throwError (ExecutionFailure "Incomplete transaction")
  -- Include preparation and state spill, before refunds and settlement.
  let consumed = toInteger vm.state.gas - toInteger result.state.gas
      burned = toInteger result.burned - toInteger vm.burned
  unless (consumed == burned) $ throwError $ ExecutionFailure $
    "Transaction " <> show index <> " consumed " <> show consumed <> " execution gas but burned " <> show burned
  logs <- liftEither $ first ExecutionFailure $ traverse concreteLog (reverse result.logs)
  let settlement = gasSettlement result
      used = body.cumulativeGas + settlement.userGas
      receipt = encodeReceipt (txTypeByte tx.txtype) success used logs
  builder <- recordIndex (fromIntegral index + 1) body.accounts result.env.contracts
    (accesses result) body.builder
  pure Body
    { accounts = result.env.contracts
    , builder
    , cumulativeGas = used
    , executionGas = body.executionGas + settlement.executionGas
    , stateGas = body.stateGas + settlement.stateGas
    , blobGasUsed = body.blobGasUsed + checked.blobGas
    , receipts = receipt : body.receipts
    , logs = logs : body.logs
    }

applyBlock :: App m => Blob.BlobSchedule -> Chain -> ExecutionBlock -> m (Either BlockError BlockResult)
applyBlock schedule parent block = runExceptT $ do
  let header = block.header
  context <- liftEither $ blockContext schedule parent header
  (beacons, _, beaconReads) <- systemCall context Unchecked beaconRootsAddress
    (word256Bytes header.parentBeaconBlockRoot) parent.accounts
  (start, _, historyReads) <- systemCall context Unchecked historyStorageAddress
    (word256Bytes header.parentHash) beacons
  initial <- recordIndex 0 parent.accounts start (beaconReads <> historyReads) BAL.empty
  body <- foldM (processTx context) (Body start 0 0 0 0 [] [] initial) (zip [0..] block.transactions)
  let withdrawn = foldl' creditWithdrawal body.accounts block.withdrawals
      receipts = reverse body.receipts
      logs = concat (reverse body.logs)
  deposits <- liftEither $ first BadDeposit $ parseDepositRequests logs
  (afterExits, exits, exitReads) <- systemCall context Checked withdrawalRequestAddress mempty withdrawn
  (afterConsolidations, consolidations, consolidationReads) <- systemCall context Checked consolidationRequestAddress mempty afterExits
  (afterDeposits, builderDeposits, depositReads) <- systemCall context Checked builderDepositContractAddress mempty afterConsolidations
  (accounts, builderExits, builderExitReads) <- systemCall context Checked builderExitContractAddress mempty afterDeposits
  let requests = executionRequests deposits exits consolidations builderDeposits builderExits
      receiptRoot = orderedTrieRoot receipts
      -- All withdrawals (including zero amounts) and the four request
      -- calls share one index. Retain their union of reads but only
      -- the net changes from the last user transaction to the end.
      withdrawalReads = (Set.fromList [LitAddr a | Withdrawal _ _ a _ <- block.withdrawals], mempty)
      postReads = withdrawalReads <> exitReads <> consolidationReads <> depositReads <> builderExitReads
      gasUsed = max body.executionGas body.stateGas
  builder <- recordIndex (fromIntegral (length receipts) + 1) body.accounts accounts postReads body.builder
  unless (BAL.withinLimit header.gasLimit builder) $
    throwError (AccessListLimitExceeded (BAL.itemCount builder))
  unless (header.gasUsed == gasUsed) $ throwError (BadGasUsed header.gasUsed gasUsed)
  liftEither $ first BadHeader $ validateDeclaredBlobGas schedule header
  unless (header.blobGasUsed == body.blobGasUsed) $
    throwError (BadBlobGasUsed header.blobGasUsed body.blobGasUsed)
  unless (header.transactionsTrie == orderedTrieRoot (map encodeTransaction block.transactions)) $
    throwError BadTransactionsRoot
  unless (header.withdrawalsRoot == orderedTrieRoot (map encodeWithdrawal block.withdrawals)) $
    throwError BadWithdrawalsRoot
  liftEither $ first BadRequests $ validateRequestsHash header.requestsHash requests
  unless (header.receiptTrie == receiptRoot) $ throwError (BadReceiptsRoot header.receiptTrie receiptRoot)
  unless (header.bloom == logsBloom logs) $ throwError BadBloom
  root <- liftEither $ first ExecutionFailure $ stateRoot accounts
  unless (header.stateRoot == root) $ throwError (BadStateRoot header.stateRoot root)
  let blockAccessList = BAL.encode builder
      actualHash = keccak' blockAccessList
  case block.suppliedAccessList of
    Just supplied | supplied /= blockAccessList -> do
      when (sameEntries supplied blockAccessList) $ throwError BadAccessListOrder
      throwError (BadAccessList (keccak' supplied) actualHash)
    _ -> pure ()
  unless (actualHash == context.expectedAccessListHash) $
    throwError (BadAccessListHash context.expectedAccessListHash actualHash)
  let n = fromIntegral header.number
      history = Map.insert n (headerHash header) parent.ancestors
      ancestors = if n >= 256 then Map.delete (n - 256) history else history
      chain = Chain {chainId = parent.chainId, tip = header, ..}
  pure BlockResult{..}

-- On a mismatch, distinguish ordering or duplication of otherwise
-- correct account entries (block format) from different content. In
-- particular, appending a phantom account can also break the order,
-- but it changes the set of entries and is an invalid access list.
sameEntries :: ByteString -> ByteString -> Bool
sameEntries a b = case (decodeRLP a, decodeRLP b) of
  (Right (List xs), Right (List ys)) ->
    Set.fromList (map rlpencode xs) == Set.fromList (map rlpencode ys)
  _ -> False

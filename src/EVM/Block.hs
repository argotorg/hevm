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
import Data.Word (Word64)
import Optics.Core

import EVM (accountEmpty, gasSettlement, codeEmpty, defaultVMOpts, makeVm)
import EVM.Blob qualified as Blob
import EVM.Block.Header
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
  } deriving Show

data BlockResult = BlockResult
  { chain :: Chain
  , receipts :: [ByteString]
  , requests :: [ByteString]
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
        <*> traverse decodeTransaction txs <*> traverse withdrawal ws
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
  pure BlockContext{ancestors = parent.ancestors, ..}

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

data SystemCall = Checked | Unchecked deriving Eq

systemCall :: App m => BlockContext -> SystemCall -> Addr -> ByteString -> World
           -> Transition m (World, ByteString)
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
    Just (VMSuccess (ConcreteBuf output)) -> pure (result.env.contracts, output)
    Just (VMFailure err)
      | mode == Unchecked -> pure (accounts, mempty)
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
  pure Body
    { accounts = result.env.contracts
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
  (beacons, _) <- systemCall context Unchecked beaconRootsAddress
    (word256Bytes header.parentBeaconBlockRoot) parent.accounts
  (start, _) <- systemCall context Unchecked historyStorageAddress
    (word256Bytes header.parentHash) beacons
  body <- foldM (processTx context) (Body start 0 0 0 0 [] []) (zip [0..] block.transactions)
  let withdrawn = foldl' creditWithdrawal body.accounts block.withdrawals
      receipts = reverse body.receipts
      logs = concat (reverse body.logs)
  deposits <- liftEither $ first BadDeposit $ parseDepositRequests logs
  (afterExits, exits) <- systemCall context Checked withdrawalRequestAddress mempty withdrawn
  (afterConsolidations, consolidations) <- systemCall context Checked consolidationRequestAddress mempty afterExits
  (afterDeposits, builderDeposits) <- systemCall context Checked builderDepositContractAddress mempty afterConsolidations
  (accounts, builderExits) <- systemCall context Checked builderExitContractAddress mempty afterDeposits
  let requests = executionRequests deposits exits consolidations builderDeposits builderExits
      receiptRoot = orderedTrieRoot receipts
  let gasUsed = max body.executionGas body.stateGas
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
  let n = fromIntegral header.number
      history = Map.insert n (headerHash header) parent.ancestors
      ancestors = if n >= 256 then Map.delete (n - 256) history else history
      chain = Chain {chainId = parent.chainId, tip = header, ..}
  pure BlockResult{..}

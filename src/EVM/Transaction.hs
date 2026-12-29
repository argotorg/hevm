module EVM.Transaction where

import EVM (accessAndBurn, accountEmpty, ceilDiv, codeEmpty, collision, initialContract, initCodeLimit,
            isCreation, isPrecompileAddr', recordTransfer, vmError)
import EVM.Blob (gasPerBlob, maxBlobsPerTx)
import EVM.Concrete qualified as Concrete
import EVM.Expr qualified as Expr
import EVM.FeeSchedule
import EVM.RLP
import EVM.Sign
import EVM.StateGas qualified as StateGas
import EVM.Types

import Optics.Core hiding (cons)

import Data.Aeson (FromJSON (..), (.:), (.:?), (.=))
import Data.Aeson qualified as JSON
import Data.Aeson.Types qualified as JSON
import Data.Bits (bit, shiftR)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Control.Monad (foldM_, guard, mfilter, unless, when)
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.ST (RealWorld, ST, stToIO)
import Control.Monad.State.Strict (State, execStateT, get, gets, modify', runState)
import Data.Word (Word8, Word64)
import GHC.Generics (Generic)
import Text.Read (readMaybe)
import Witch (into, unsafeInto)

-- The access list is ordered and may contain duplicate addresses or keys.
-- Only the VM's warm set deduplicates them.
data AccessListEntry = AccessListEntry
  { address :: Addr
  , storageKeys :: [W256]
  } deriving (Eq, Show, Generic)

instance JSON.ToJSON AccessListEntry

data Authorization = Authorization
  { chainId :: W256
  , address :: Addr
  , nonce   :: Word64
  , yParity :: Word8
  , r       :: W256
  , s       :: W256
  } deriving (Eq, Show)

data FeeCaps = FeeCaps
  { priority :: W256
  , maximumFee :: W256
  } deriving (Eq, Show)

-- Put type-specific fields in their envelopes: signing must never have to
-- guess whether a fee cap, blob list or authorization list is present.
data TxType
  = LegacyTransaction W256
  | AccessListTransaction W256
  | EIP1559Transaction FeeCaps
  | EIP4844Transaction FeeCaps W256 [W256]
  | EIP7702Transaction FeeCaps [Authorization]
  deriving (Eq, Show)

txTypeByte :: TxType -> Word8
txTypeByte = \case
  LegacyTransaction{}     -> 0
  AccessListTransaction{} -> 1
  EIP1559Transaction{}    -> 2
  EIP4844Transaction{}    -> 3
  EIP7702Transaction{}    -> 4

feeCaps :: TxType -> FeeCaps
feeCaps = \case
  LegacyTransaction price     -> FeeCaps price price
  AccessListTransaction price -> FeeCaps price price
  EIP1559Transaction caps     -> caps
  EIP4844Transaction caps _ _ -> caps
  EIP7702Transaction caps _   -> caps

authorizations :: TxType -> [Authorization]
authorizations (EIP7702Transaction _ auths) = auths
authorizations _ = []

blobHashes :: TxType -> [W256]
blobHashes (EIP4844Transaction _ _ hashes) = hashes
blobHashes _ = []

data Transaction = Transaction
  { txdata     :: ByteString
  , gasLimit   :: Word64
  , nonce      :: W256
  , r          :: W256
  , s          :: W256
  , toAddr     :: Maybe Addr
  , v          :: W256
  , value      :: W256
  , txtype     :: TxType
  , accessList :: [AccessListEntry]
  , chainId    :: W256
  } deriving (Eq, Show)

emptyTransaction :: Transaction
emptyTransaction = Transaction
  { txdata = mempty, gasLimit = 0, nonce = 0, r = 0, s = 0
  , toAddr = Nothing, v = 0, value = 0, accessList = []
  , txtype = EIP1559Transaction (FeeCaps 0 0)
  , chainId = 1
  }

txAccessMap :: Transaction -> Map Addr [W256]
txAccessMap tx = Map.fromListWith (++) [(a.address, a.storageKeys) | a <- tx.accessList]

authorizationFields :: Authorization -> [RLP]
authorizationFields a =
  [rlpWord256 a.chainId, rlpAddrFull a.address, rlpWord256 (into a.nonce)]

authorizationRLP :: Authorization -> RLP
authorizationRLP a = List $ authorizationFields a <>
  [rlpWord256 (into a.yParity), rlpWord256 a.r, rlpWord256 a.s]

-- EIP-2's restriction applies to transactions and EIP-7702 authorizations,
-- not to the ECRECOVER precompile itself.
recoverSigner :: W256 -> W256 -> W256 -> ByteString -> Maybe Addr
recoverSigner parity r s message = do
  let order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
  guard (parity <= 1 && 0 < r && r < order && 0 < s && s <= order `div` 2)
  ecrec (27 + parity) r s (keccak' message)

authority :: Authorization -> Maybe Addr
authority a = recoverSigner (into a.yParity) a.r a.s $
  BS.cons 0x05 (rlpList $ authorizationFields a)

-- Legacy signatures use 27/28 or EIP-155's chain-dependent v. For typed
-- transactions the signed payload includes chainId and v is just parity.
sender :: Transaction -> Maybe Addr
sender tx = do
  parity <- case tx.txtype of
    LegacyTransaction{}
      | tx.v == 27 || tx.v == 28 -> pure (tx.v - 27)
      | tx.v >= 35 && (tx.v - 35) `div` 2 == tx.chainId -> pure ((tx.v - 35) `mod` 2)
      | otherwise -> Nothing
    _ -> pure tx.v
  recoverSigner parity tx.r tx.s (signingData tx)

sign :: Integer -> Transaction -> Transaction
sign sk tx = tx { v = v, r = r, s = s }
  where
    (recId, r, s) = EVM.Sign.sign (keccak' $ signingData tx) sk
    parity = into recId - 27
    v = case tx.txtype of
      LegacyTransaction{} | tx.v >= 35 -> 35 + 2 * tx.chainId + parity
                          | otherwise -> into recId
      _ -> parity

-- The ordered, unsigned fields common to signing and wire encoding.
payload :: Transaction -> [RLP]
payload tx = prefix <> body <> suffix
  where
    caps = feeCaps tx.txtype
    prefix = case tx.txtype of
      LegacyTransaction price -> [rlpWord256 tx.nonce, rlpWord256 price]
      AccessListTransaction price -> typed <> [rlpWord256 price]
      _ -> typed <> [rlpWord256 caps.priority, rlpWord256 caps.maximumFee]
    typed = [rlpWord256 tx.chainId, rlpWord256 tx.nonce]
    body =
      [ rlpWord256 (into tx.gasLimit)
      , maybe (BS mempty) rlpAddrFull tx.toAddr
      , rlpWord256 tx.value
      , BS tx.txdata
      ]
    access = List [List [rlpAddrFull a.address, List (map rlpWordFull a.storageKeys)] | a <- tx.accessList]
    suffix = case tx.txtype of
      LegacyTransaction{} -> []
      EIP4844Transaction _ cap hashes -> [access, rlpWord256 cap, List (map rlpWordFull hashes)]
      EIP7702Transaction _ auths -> [access, List (map authorizationRLP auths)]
      _ -> [access]

envelope :: TxType -> [RLP] -> ByteString
envelope LegacyTransaction{} = rlpList
envelope ty = BS.cons (txTypeByte ty) . rlpList

signingData :: Transaction -> ByteString
signingData tx = envelope tx.txtype $ payload tx <> case tx.txtype of
  LegacyTransaction{} | tx.v >= 35 -> map rlpWord256 [tx.chainId, 0, 0]
  _ -> []

encodeTransaction :: Transaction -> ByteString
encodeTransaction tx = envelope tx.txtype $
  payload tx <> map rlpWord256 [tx.v, tx.r, tx.s]

-- | The execution charge and calldata floor share the sender/recipient
-- base (EIP-2780) and the data cost of every access list entry (EIP-7981).
-- Only the execution charge is deducted before dispatch.
intrinsicCosts :: FeeSchedule Word64 -> Addr -> Transaction -> (Word64, Word64)
intrinsicCosts fs origin tx = (execution, dataFloor)
  where
    recipient = case tx.toAddr of
      Nothing -> fs.g_txcreate
      Just addr | addr == origin -> 0
                | tx.value == 0 -> fs.g_cold_account_access
                | otherwise -> fs.g_cold_account_access + fs.g_txvalue
    addresses = fromIntegral (length tx.accessList)
    keys = sum [fromIntegral (length entry.storageKeys) | entry <- tx.accessList]
    accessData = fs.g_txdatafloor * (20 * addresses + 32 * keys)
    base = fs.g_transaction + recipient + accessData
    bytes = fromIntegral (BS.length tx.txdata)
    zeros = fromIntegral (BS.count 0 tx.txdata)
    initcode = if isNothing tx.toAddr then fs.g_initcodeword * ceilDiv bytes 32 else 0
    execution = base + initcode
      + fs.g_txdatazero * zeros + fs.g_txdatanonzero * (bytes - zeros)
      + fs.g_access_list_address * addresses + fs.g_access_list_storage_key * keys
      + fs.g_txauth * fromIntegral (length (authorizations tx.txtype))
    dataFloor = base + fs.g_txdatafloor * bytes

txGasCost :: FeeSchedule Word64 -> Addr -> Transaction -> Word64
txGasCost fs origin = fst . intrinsicCosts fs origin

txdataFloorGas :: FeeSchedule Word64 -> Addr -> Transaction -> Word64
txdataFloorGas fs origin = snd . intrinsicCosts fs origin

txMaxGasLimit :: Word64
txMaxGasLimit = bit 24

txMaxTotalGasLimit :: Word64
txMaxTotalGasLimit = bit 32 - 1

-- | Budgets and prices for the next transaction in a block.
data TxContext = TxContext
  { chainId           :: W256
  , schedule          :: FeeSchedule Word64
  , maxCodeSize       :: W256
  , baseFee           :: W256
  , blobPrice         :: W256
  , gasAvailable      :: Word64
  , stateGasAvailable :: Word64
  , blobGasAvailable  :: Word64
  } deriving Show

-- | Invalid inclusion is distinct from failure after the transaction
-- has already paid for gas and advanced the sender nonce.
data TxError
  = IntrinsicGasTooLow
  | BelowDataFloor
  | InitCodeTooLarge
  | GasLimitTooHigh
  | NonceTooHigh
  | PriorityAboveMax
  | BlockGasExceeded
  | BlockBlobGasExceeded
  | WrongChain
  | InvalidSignature
  | FeeBelowBase
  | MissingBlobs
  | TooManyBlobs
  | WrongBlobVersion
  | BlobFeeBelowBase
  | BlobCreation
  | SetCodeCreation
  | EmptyAuthorizations
  | NonceMismatch Ordering
  | InsufficientFunds
  | InvalidSender
  deriving (Eq, Show)

data CheckedTx = CheckedTx
  { transaction  :: Transaction
  , origin       :: Addr
  , intrinsicGas :: Word64
  , dataFloor    :: Word64
  , reservoir    :: Word64
  , price        :: W256
  , tip          :: W256
  , blobGas      :: Word64
  , blobCharge   :: W256
  } deriving (Eq, Show)

-- | Validate a signed envelope against the state immediately before
-- execution. In particular, check affordability at the caps, but charge
-- at the effective prices. Use unbounded products for the former.
validateTransaction :: TxContext -> Map (Expr EAddr) Contract -> Transaction -> Either TxError CheckedTx
validateTransaction ctx accounts tx = do
  let check condition err = unless condition (Left err)
      caps = feeCaps tx.txtype
  -- Chain and signature precede all static checks: the signed sender
  -- determines whether this transaction pays for a recipient.
  case tx.txtype of
    LegacyTransaction{}
      | tx.v == 27 || tx.v == 28 -> pure ()
      | tx.v < 35 || (tx.v - 35) `div` 2 > into (maxBound :: Word64) -> Left InvalidSignature
    _ -> check (tx.chainId == ctx.chainId) WrongChain
  origin <- maybe (Left InvalidSignature) Right (sender tx)
  check (tx.nonce < into (maxBound :: Word64)) NonceTooHigh
  check (isJust tx.toAddr || fromIntegral (BS.length tx.txdata) <= initCodeLimit ctx.maxCodeSize) InitCodeTooLarge
  check (tx.gasLimit <= txMaxTotalGasLimit) GasLimitTooHigh
  check (caps.priority <= caps.maximumFee) PriorityAboveMax
  blobCap <- case tx.txtype of
    EIP4844Transaction _ cap hashes -> do
      check (not (null hashes)) MissingBlobs
      check (length hashes <= maxBlobsPerTx) TooManyBlobs
      check (all (\h -> shiftR h 248 == 1) hashes) WrongBlobVersion
      check (isJust tx.toAddr) BlobCreation
      pure cap
    EIP7702Transaction _ auths -> do
      check (isJust tx.toAddr) SetCodeCreation
      check (not (null auths)) EmptyAuthorizations
      pure 0
    _ -> pure 0
  let (intrinsicGas, dataFloor) = intrinsicCosts ctx.schedule origin tx
  check (intrinsicGas <= tx.gasLimit) IntrinsicGasTooLow
  check (dataFloor <= tx.gasLimit) BelowDataFloor
  check (max intrinsicGas dataFloor <= txMaxGasLimit) IntrinsicGasTooLow

  -- EIP-8037 caps execution, but all of the gas can fund state charges.
  let executionLimit = min txMaxGasLimit tx.gasLimit
      reservoir = tx.gasLimit - executionLimit
      blobGas = gasPerBlob * fromIntegral (length (blobHashes tx.txtype))
  check (executionLimit <= ctx.gasAvailable) BlockGasExceeded
  check (tx.gasLimit <= ctx.stateGasAvailable) BlockGasExceeded
  check (blobGas <= ctx.blobGasAvailable) BlockBlobGasExceeded
  check (caps.maximumFee >= ctx.baseFee) FeeBelowBase
  check (blobGas == 0 || blobCap >= ctx.blobPrice) BlobFeeBelowBase
  let account = Map.findWithDefault newAccount (LitAddr origin) accounts
      maxPayment = toInteger tx.value + toInteger tx.gasLimit * toInteger caps.maximumFee
                     + toInteger blobGas * toInteger blobCap
      tip = min caps.priority (caps.maximumFee - ctx.baseFee)
      price = ctx.baseFee + tip
      blobCharge = into blobGas * ctx.blobPrice
  case compare tx.nonce (into (fromMaybe 0 account.nonce)) of
    EQ -> pure ()
    ordering -> Left (NonceMismatch ordering)
  check (maxPayment <= toInteger (forceLit account.balance)) InsufficientFunds
  check (codeEmpty account || isJust (delegationTarget account)) InvalidSender
  pure CheckedTx{transaction = tx, ..}

-- | Install the signed transaction in a block context. The CREATE address
-- uses the validated nonce before the sender is incremented.
transactionOptions :: CheckedTx -> Map (Expr EAddr) Contract -> VMOpts Concrete -> VMOpts Concrete
transactionOptions checked accounts opts =
  opts
    { contract = contract
    , address = target
    , caller = LitAddr checked.origin
    , origin = LitAddr checked.origin
    , value = Lit tx.value
    , calldata = (input, [])
    , gas = tx.gasLimit - checked.reservoir - checked.intrinsicGas
    , stateGas = checked.reservoir
    , gaslimit = tx.gasLimit
    , gasprice = checked.price
    , priorityFee = checked.tip
    , txdataFloorGas = checked.dataFloor
    , create = isNothing tx.toAddr
    , txBlobHashes = Just (blobHashes tx.txtype)
    , txAccessList = Map.mapKeys LitAddr (txAccessMap tx)
    }
  where
    tx = checked.transaction
    (target, contract, input) = case tx.toAddr of
      Just a -> (LitAddr a, Map.findWithDefault newAccount (LitAddr a) accounts, ConcreteBuf tx.txdata)
      Nothing -> (Concrete.createAddress checked.origin (unsafeInto tx.nonce),
                  initialContract (InitCode tx.txdata mempty), mempty)

-- RPC quantities may be padded in blockchain fixtures. Check the bounds
-- before converting: reading directly into a finite word may wrap.
quantity :: forall a. (Integral a, Bounded a) => JSON.Value -> JSON.Parser a
quantity = JSON.withText "unsigned transaction quantity" $ \txt ->
  case readMaybe (Text.unpack txt) of
    Just n | n >= 0 && n <= toInteger (maxBound @a) -> pure $! fromInteger n
    _ -> fail $ "Invalid transaction quantity: " <> Text.unpack txt

fixedBytes :: Int -> JSON.Value -> JSON.Parser W256
fixedBytes size val = do
  ByteStringS bytes <- parseJSON val
  unless (BS.length bytes == size) $ fail $ "Expected " <> show size <> " bytes"
  pure $! word bytes

addressField :: JSON.Object -> JSON.Key -> JSON.Parser Addr
addressField obj key = unsafeInto <$> (obj .: key >>= fixedBytes 20)

instance FromJSON AccessListEntry where
  parseJSON = JSON.withObject "AccessListEntry" $ \obj ->
    AccessListEntry <$> addressField obj "address"
                    <*> (obj .: "storageKeys" >>= traverse (fixedBytes 32))

instance FromJSON Authorization where
  parseJSON = JSON.withObject "Authorization" $ \obj -> do
    chainId <- obj .: "chainId" >>= quantity
    address <- addressField obj "address"
    nonce <- obj .: "nonce" >>= quantity
    v <- obj .:? "v" >>= traverse quantity
    yParity <- obj .:? "yParity" >>= \case
      Just p -> do
        y <- quantity p
        unless (maybe True (== y) v) $ fail "Inconsistent authorization parity"
        pure y
      Nothing -> maybe (fail "Missing authorization parity") pure v
    r <- obj .: "r" >>= quantity
    s <- obj .: "s" >>= quantity
    pure Authorization{..}

instance FromJSON Transaction where
  parseJSON = JSON.withObject "Transaction" $ \obj -> do
    ty <- maybe (pure 0) (quantity @Word8) =<< obj .:? "type"
    let getWord key = obj .: key >>= quantity @W256
        caps = FeeCaps <$> getWord "maxPriorityFeePerGas" <*> getWord "maxFeePerGas"
    txtype <- case ty of
      0 -> LegacyTransaction <$> getWord "gasPrice"
      1 -> AccessListTransaction <$> getWord "gasPrice"
      2 -> EIP1559Transaction <$> caps
      3 -> EIP4844Transaction <$> caps <*> getWord "maxFeePerBlobGas"
             <*> (obj .: "blobVersionedHashes" >>= traverse (fixedBytes 32))
      4 -> EIP7702Transaction <$> caps <*> obj .: "authorizationList"
      _ -> fail $ "Unknown transaction type " <> show ty
    accessList <- if ty == 0 then pure [] else obj .: "accessList"
    v <- getWord "v"
    chainId <- if ty /= 0 then getWord "chainId" else
      pure $ if v >= 35 then (v - 35) `div` 2 else 0
    nonce <- getWord "nonce"
    gasLimit <- obj .: "gasLimit" >>= quantity
    value <- getWord "value"
    r <- getWord "r"
    s <- getWord "s"
    toAddr <- obj .: "to" >>= \case
      JSON.Null -> pure Nothing
      JSON.String "" -> pure Nothing
      JSON.String "0x" -> pure Nothing
      addr -> Just . unsafeInto <$> fixedBytes 20 addr
    ByteStringS txdata <- obj .: "data"
    pure Transaction{..}

instance JSON.ToJSON Authorization where
  toJSON a = JSON.object
    [ "chainId" .= show a.chainId
    , "address" .= a.address
    , "nonce" .= show (into @W256 a.nonce)
    , "yParity" .= show (into @W256 a.yParity)
    , "r" .= show a.r
    , "s" .= show a.s
    ]

-- Geth's transaction JSON uses input/gas in place of data/gasLimit.
instance JSON.ToJSON Transaction where
  toJSON tx = JSON.object $
    [ "input" .= ByteStringS tx.txdata
    , "gas" .= show (into @W256 tx.gasLimit)
    , "v" .= show tx.v
    , "r" .= show tx.r
    , "s" .= show tx.s
    , "to" .= tx.toAddr
    , "nonce" .= show tx.nonce
    , "value" .= show tx.value
    , "type" .= show (into @W256 $ txTypeByte tx.txtype)
    , "chainId" .= show tx.chainId
    ] <> case tx.txtype of
      LegacyTransaction price -> ["gasPrice" .= show price]
      AccessListTransaction price -> ["gasPrice" .= show price, "accessList" .= tx.accessList]
      EIP1559Transaction caps -> dynamic caps
      EIP4844Transaction caps cap hashes -> dynamic caps <>
        ["maxFeePerBlobGas" .= show cap, "blobVersionedHashes" .= hashes]
      EIP7702Transaction caps auths -> dynamic caps <> ["authorizationList" .= auths]
    where
      dynamic caps =
        [ "maxPriorityFeePerGas" .= show caps.priority
        , "maxFeePerGas" .= show caps.maximumFee
        , "accessList" .= tx.accessList
        ]

accountAt :: Expr EAddr -> Getter (Map (Expr EAddr) Contract) Contract
accountAt a = (at a) % (to $ fromMaybe newAccount)

touchAccount :: Expr EAddr -> Map (Expr EAddr) Contract -> Map (Expr EAddr) Contract
touchAccount a = Map.insertWith (flip const) a newAccount

newAccount :: Contract
newAccount = initialContract (RuntimeCode (ConcreteRuntimeCode ""))

-- Keep the partial state on failure: the reads, unlike the writes and
-- gas meter, must survive preparation rollback (EIP-7928).
type Preparation = ExceptT EvmError (State (VM Concrete))

chargeExecution :: Word64 -> Preparation ()
chargeExecution amount = do
  gas <- gets (.state.gas)
  when (gas < amount) $ throwError (OutOfGas gas amount)
  modify' $ \vm -> vm & #state % #gas .~ gas - amount
                      & #burned %~ (+ amount)

chargeState :: Word64 -> Preparation ()
chargeState amount = do
  frame <- gets (.state)
  case StateGas.charge amount frame.gas frame.reservoir of
    Nothing -> throwError (OutOfGas (frame.gas + frame.reservoir.left) amount)
    Just (remaining, meter) -> do
      chargeExecution (frame.gas - remaining)
      modify' $ #state % #reservoir .~ meter

readPreparationAccount :: Expr EAddr -> Preparation Contract
readPreparationAccount addr = do
  modify' $ \vm -> vm & #tx % #accountReads %~ Set.insert addr
                      & #tx % #subState % #accessedAddresses %~ Set.insert addr
  gets (view (#env % #contracts % accountAt addr))

-- Neither set can be inferred from warmth: skipped tuples warm accounts,
-- and an already paid-for designation may have been cleared.
data AuthorityCharges = AuthorityCharges
  { paidWrites :: !(Set.Set (Expr EAddr))
  , paidIndicators :: !(Set.Set (Expr EAddr))
  }

-- EIP-7702 warms the recovered authority before checking its code
-- and current nonce. A skipped tuple never pays a runtime charge.
validateAuthorization :: Authorization -> Preparation (Maybe (Expr EAddr, Contract))
validateAuthorization auth = do
  chain <- gets (.env.chainId)
  let signer = do
        guard (auth.chainId == 0 || auth.chainId == chain)
        guard (auth.nonce < maxBound)
        LitAddr <$> authority auth
  case signer of
    Nothing -> pure Nothing
    Just addr -> do
      old <- readPreparationAccount addr
      pure $ do
        guard (codeEmpty old || isJust (delegationTarget old))
        guard (old.nonce == Just (fromIntegral auth.nonce))
        pure (addr, old)

applyAuthorization :: AuthorityCharges -> Authorization -> Preparation AuthorityCharges
applyAuthorization paid auth = validateAuthorization auth >>= \case
  Nothing -> pure paid
  Just (addr, old) -> do
    -- EELS account_exists tests trie membership, not liveness.
    -- An explicitly allocated empty authority already owns a leaf.
    exists <- gets (Map.member addr . (.env.contracts))
    unless exists $ chargeState StateGas.newAccountCost
    unless (Set.member addr paid.paidWrites) $
      gets (.block.schedule.g_account_write) >>= chargeExecution
    -- Remember a pre-existing indicator even when the first successful
    -- tuple clears it. A later set is then free.
    let indicators = if codeEmpty old then paid.paidIndicators else Set.insert addr paid.paidIndicators
        clearing = auth.address == 0
    unless (clearing || Set.member addr indicators) $ chargeState StateGas.delegationCost
    let bytes = if clearing then "" else "\xef\x01\x00" <> word160Bytes auth.address
        designation = initialContract (RuntimeCode (ConcreteRuntimeCode bytes))
        updated = (old :: Contract)
          { nonce = Just (fromIntegral auth.nonce + 1)
          , code = designation.code
          , codehash = designation.codehash
          , opIxMap = designation.opIxMap
          }
    modify' $ #env % #contracts %~ Map.insert addr updated
    pure AuthorityCharges
      { paidWrites = Set.insert addr paid.paidWrites
      , paidIndicators = if clearing then indicators else Set.insert addr indicators
      }

-- | Resolve exactly one hop after all authorizations. ADDRESS, storage
-- and balance belong to the recipient; code and jumps use the target.
loadDestination :: Preparation ()
loadDestination = do
  vm <- get
  let recipient = vm.tx.toAddr
      fees = vm.block.schedule
  destination <- readPreparationAccount recipient
  if vm.tx.isCreate
    then do
      when (collision (Just destination)) $ throwError AddressCollision
      when (accountEmpty destination) $ chargeState StateGas.newAccountCost
      modify' $ #tx % #subState % #createdContracts %~ Set.insert recipient
    else do
      when (vm.tx.value /= Lit 0 && accountEmpty destination) $ chargeState StateGas.newAccountCost
      case delegationTarget destination of
        Nothing -> modify' $ #state % #code .~ destination.code
        Just addr -> do
          let target = LitAddr addr
              warm = Set.member target vm.tx.subState.accessedAddresses
          chargeExecution $ if warm then fees.g_warm_storage_read else fees.g_cold_account_access
          implementation <- readPreparationAccount target
          let code = if isPrecompileAddr' addr then newAccount.code else implementation.code
          modify' $ \v -> v & #state % #code .~ code
                            & #state % #callEnv % #codeContract .~ target

-- | On preparation failure the transaction is included, but none of its
-- authorizations or state charges survive. Finalize from the original
-- meter and the snapshot *after* sender payment and nonce increment.
prepareFrame :: [Authorization] -> VM Concrete -> ST RealWorld (VM Concrete)
prepareFrame auths charged =
  case runState (runExceptT prepare) charged of
    (Left err, failed) -> execStateT (vmError err) $
      charged & #tx % #txReversion .~ charged.env.contracts
              & #tx % #accountReads .~ failed.tx.accountReads
    (Right (), ready) -> pure $ startExecution ready
  where
    prepare = do
      unless (null auths) $ do
        let tx = charged.tx
            writes = if tx.value == Lit 0 then Set.singleton tx.origin else Set.fromList [tx.origin, tx.toAddr]
        foldM_ applyAuthorization (AuthorityCharges writes mempty) auths
        -- Only the following frame's state charges are refillable.
        modify' $ #state % #reservoir %~ StateGas.commit
      loadDestination

initCheckedTx :: CheckedTx -> VM Concrete -> ST RealWorld (VM Concrete)
initCheckedTx checked vm =
  prepareFrame (authorizations checked.transaction.txtype) $
    chargeTx checked.blobCharge vm
      & #tx % #accountReads .~ Set.fromList [vm.tx.origin, vm.block.coinbase]

-- System calls share top-level warmth and delegation costs, but have
-- neither a sender deposit nor an implicit read of the system address.
initSystemCall :: VM Concrete -> ST RealWorld (VM Concrete)
initSystemCall vm = prepareFrame [] $
  vm & #tx % #isSystem .~ True
     & #tx % #subState % #touchedAccounts .~ []

-- | Standalone call to a fetched account. As in loadDestination, charge
-- before reading the implementation, and follow exactly one designation.
initRpcTx :: VMOps t => (Addr -> IO Contract) -> VM t -> IO (VM t)
initRpcTx fetch vm
  | not vm.tx.isCreate, Just addr <- delegationTarget destination = do
      let target = LitAddr addr
          -- On OOG revert to sender setup, before the value transfer.
          snapshot = (chargeTx 0 vm).env.contracts
      metered <- stToIO $ execStateT (accessAndBurn target 0 (pure ())) $
        vm & #tx % #txReversion .~ snapshot
      case metered.result of
        Just _ -> pure metered
        Nothing -> do
          -- A delegated precompile executes empty bytes. Keep any loaded
          -- account metadata without requesting it solely to read code.
          implementation <- if isPrecompileAddr' addr || target == vm.tx.toAddr
            then pure $ view (accountAt target) vm.env.contracts
            else fetch addr
          let code = if isPrecompileAddr' addr then newAccount.code else implementation.code
          pure $ initTx $ metered
            & #env % #contracts % at target .~ Just implementation
            & #state % #callEnv % #codeContract .~ target
            & #state % #code .~ code
  | otherwise = pure $ initTx vm
  where
    destination = view (accountAt vm.tx.toAddr) vm.env.contracts

-- | An already configured VM without a signed transaction envelope.
-- makeVm may have installed the initcode itself at the deployment address.
initTx :: VM t -> VM t
initTx vm
  | vm.tx.isCreate && collision (mfilter (not . isCreation . (.code)) existing) =
      -- Let the normal standalone finalizer report the collision.
      charged & #tx % #txReversion .~ charged.env.contracts
              & #state % #code .~ newAccount.code
  | otherwise = startExecution charged
  where
    charged = chargeTx 0 vm
    existing = Map.lookup vm.state.callEnv.contract charged.env.contracts

chargeTx :: W256 -> VM t -> VM t
chargeTx blobCharge vm =
  let deposit = vm.tx.gasprice * into vm.tx.gaslimit + blobCharge
      pay = over #nonce (fmap (+ 1)) . over #balance (`Expr.sub` Lit deposit)
  in vm & #env % #contracts %~
       (Map.adjust pay vm.tx.origin . touchAccount vm.tx.origin)

-- | The frame's rollback preserves authorizations, but not deployment
-- or value transfer.
startExecution :: VM t -> VM t
startExecution vm =
  let toAddr = vm.state.callEnv.contract
      value = vm.state.callEnv.callvalue
      preState = vm.env.contracts
      oldBalance = view (accountAt toAddr % #balance) preState
      initState = if vm.tx.isCreate
        then Map.insert toAddr (initialContract vm.state.code & #balance .~ oldBalance) preState
        else touchAccount toAddr preState
      transfer = if value == Lit 0 then id else
          Map.adjust (over #balance (`Expr.sub` value)) vm.tx.origin
        . Map.adjust (over #balance (Expr.add value)) toAddr
  in recordTransfer vm.tx.origin toAddr value vm
        & #env % #contracts .~ transfer initState
        & #tx % #txReversion .~ preState

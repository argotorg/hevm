-- | EIP-7928 block access lists for concrete execution.
module EVM.BlockAccessList
  ( Builder, empty, recordIndex, encode, root, itemCount, withinLimit
  ) where

import Control.Monad (foldM, when)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Merge.Strict qualified as Merge
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Set (Set)
import Data.Word (Word32, Word64)

import EVM.RLP
import EVM.Types

-- A slot with no changes is a read. Keeping both in one map makes
-- promotion permanent across indices and counts each key exactly once.
type Changes a = Map Word64 a

data AccountChanges = AccountChanges
  { slots :: !(Map W256 (Changes W256))
  , balances :: !(Changes W256)
  , nonces :: !(Changes W64)
  , codes :: !(Changes ByteString)
  } deriving Eq

noChanges :: AccountChanges
noChanges = AccountChanges mempty mempty mempty mempty

merge :: AccountChanges -> AccountChanges -> AccountChanges
merge a b = AccountChanges
  { slots = Map.unionWith Map.union a.slots b.slots
  , balances = a.balances <> b.balances
  , nonces = a.nonces <> b.nonces
  , codes = a.codes <> b.codes
  }

newtype Builder = Builder (Map Addr AccountChanges)

empty :: Builder
empty = Builder mempty

-- | Supply the complete worlds before and after one index, once per
-- index. All pre-execution calls share index 0, each transaction has its
-- own index, and withdrawals and post-execution calls share the last.
-- Accesses include reverted frames and the implicit reads of SSTORE.
recordIndex
  :: Word64
  -> Map (Expr EAddr) Contract -> Map (Expr EAddr) Contract
  -> Set (Expr EAddr) -> Set (Expr EAddr, W256)
  -> Builder -> Either String Builder
recordIndex index before after accountReads storageReads (Builder previous) = do
  when (index > fromIntegral (maxBound :: Word32)) $ Left "block access index exceeds uint32"
  touched <- foldM (\m a -> add m a noChanges) previous accountReads
  accessed <- foldM readSlot touched storageReads
  Builder <$> foldM diff accessed (Map.keysSet before <> Map.keysSet after)
  where
    concreteAddress :: Expr EAddr -> Either String Addr
    concreteAddress (LitAddr a) = Right a
    concreteAddress _ = Left "symbolic block access list address"

    add m a changes = do
      addr <- concreteAddress a
      pure $! Map.insertWith merge addr changes m
    readSlot m (a, key) = add m a noChanges { slots = Map.singleton key mempty }

    diff m a = do
      addr <- concreteAddress a
      let post = Map.lookup a after
      old <- snapshot (Map.lookup a before)
      new <- snapshot post
      -- EELS destroy_storage wipes a deployable account on creation or
      -- deletion without reading or writing each old key. hevm retains
      -- explicit SSTORE zeros, which still diff against the old value.
      -- Otherwise a missing key in a sparse post-store is a slot clear.
      let wiped = old.nonce == 0 && BS.null old.code && (isNothing post || new.nonce /= 0)
          changes = AccountChanges
            { slots = storageChanges index wiped old.storage new.storage
            , balances = changed old.balance new.balance
            , nonces = changed old.nonce new.nonce
            , codes = if ptrEq old.code new.code then mempty else changed old.code new.code
            }
      pure $! if changes == noChanges then m else Map.insertWith merge addr changes m

    changed :: Eq a => a -> a -> Changes a
    changed old new = if old == new then mempty else Map.singleton index new

data Snapshot = Snapshot
  { balance :: W256
  , nonce :: W64
  , code :: ByteString
  , storage :: Map W256 W256
  }

snapshot :: Maybe Contract -> Either String Snapshot
snapshot Nothing = Right (Snapshot 0 0 "" mempty)
snapshot (Just c) = do
  balance <- case c.balance of
    Lit value -> Right value
    _ -> Left "symbolic balance"
  nonce <- maybe (Left "unknown nonce") Right c.nonce
  code <- case c.code of
    RuntimeCode (ConcreteRuntimeCode bytes) -> Right bytes
    _ -> Left "expected concrete runtime code"
  storage <- case c.storage of
    ConcreteStore slots | not c.chainStorage -> Right slots
    _ -> Left "expected complete concrete storage"
  pure Snapshot{..}

storageChanges :: Word64 -> Bool -> Map W256 W256 -> Map W256 W256 -> Map W256 (Changes W256)
storageChanges index wiped old new
  | ptrEq old new = mempty
  | otherwise = Merge.merge removed added updated old new
  where
    removed | wiped = Merge.dropMissing
            | otherwise = Merge.mapMaybeMissing (\_ value -> write value 0)
    added = Merge.mapMaybeMissing (\_ -> write 0)
    updated = Merge.zipWithMaybeMatched (\_ -> write)
    write a b = if a == b then Nothing else Just (Map.singleton index b)

encode :: Builder -> ByteString
encode (Builder accounts) = rlpList (map account (Map.toAscList accounts))
  where
    account (addr, c) = List
      [ rlpAddrFull addr
      , List [List [rlpWord256 key, changes rlpWord256 values]
             | (key, values) <- Map.toAscList c.slots, not (Map.null values)]
      , List [rlpWord256 key | (key, values) <- Map.toAscList c.slots, Map.null values]
      , changes rlpWord256 c.balances
      , changes (BS . asBE) c.nonces
      , changes BS c.codes
      ]
    changes f values = List
      [List [BS (asBE i), f value] | (i, value) <- Map.toAscList values]

root :: Builder -> W256
root = keccak' . encode

itemCount :: Builder -> Word64
itemCount (Builder accounts) =
  Map.foldl' (\n c -> n + 1 + fromIntegral (Map.size c.slots)) 0 accounts

withinLimit :: Word64 -> Builder -> Bool
withinLimit gasLimit builder = itemCount builder <= gasLimit `div` 2000

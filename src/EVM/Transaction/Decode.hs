module EVM.Transaction.Decode (decodeTransaction) where

import Data.Bifunctor (first)
import Data.ByteString qualified as BS
import Data.Word (Word8)

import EVM.RLP
import EVM.Transaction
import EVM.Types (Addr, W256, word)

-- | Decode one item from a block's transaction list. EIP-2718 wraps a
-- typed envelope in a byte string, but leaves a legacy list unwrapped.
-- Signature validity and admission are checked by validateTransaction.
decodeTransaction :: RLP -> Either String Transaction
decodeTransaction (List [n, price, gas, dest, amount, input, sigV, sigR, sigS]) = do
  ty <- LegacyTransaction <$> uint "gasPrice" price
  signed ty Nothing (List []) (n, gas, dest, amount, input) (sigV, sigR, sigS)
decodeTransaction (List _) = Left "Legacy transaction: expected 9 fields"
decodeTransaction (BS bytes) = case BS.uncons bytes of
  Nothing -> Left "Empty transaction envelope"
  Just (tag, body)
    | tag >= 1 && tag <= 4 -> first (("Type " <> show tag <> " transaction: ") <>) $
        decodeRLP body >>= typed tag
    | otherwise -> Left ("Unknown transaction type " <> show tag)

typed :: Word8 -> RLP -> Either String Transaction
typed 1 (List [cid, n, price, gas, dest, amount, input, access, sigV, sigR, sigS]) = do
  ty <- AccessListTransaction <$> uint "gasPrice" price
  signed ty (Just cid) access (n, gas, dest, amount, input) (sigV, sigR, sigS)
typed tag (List (cid:n:tip:cap:gas:dest:amount:input:access:rest)) | tag /= 1 = do
  caps <- FeeCaps <$> uint "maxPriorityFeePerGas" tip <*> uint "maxFeePerGas" cap
  let build ty = signed ty (Just cid) access (n, gas, dest, amount, input)
  case (tag, rest) of
    (2, [sigV, sigR, sigS]) -> build (EIP1559Transaction caps) (sigV, sigR, sigS)
    (3, [blobCap, hashes, sigV, sigR, sigS]) -> do
      fee <- uint "maxFeePerBlobGas" blobCap
      blobs <- list "blobVersionedHashes" (fixed "versioned hash" 32) hashes
      build (EIP4844Transaction caps fee blobs) (sigV, sigR, sigS)
    (4, [auths, sigV, sigR, sigS]) -> do
      entries <- list "authorizationList" authorization auths
      build (EIP7702Transaction caps entries) (sigV, sigR, sigS)
    _ -> Left "malformed signed payload"
typed _ _ = Left "malformed signed payload"

signed :: TxType -> Maybe RLP -> RLP -> (RLP, RLP, RLP, RLP, RLP) -> (RLP, RLP, RLP)
       -> Either String Transaction
signed txtype cid access (n, gas, dest, amount, input) (sigV, sigR, sigS) = do
  v <- uint "v" sigV
  r <- uint "r" sigR
  s <- uint "s" sigS
  chainId <- case cid of
    Nothing -> pure $ if v >= 35 then (v - 35) `div` 2 else 0
    Just c -> decodeRLPInteger "chainId" 8 c
  nonce <- case txtype of
    EIP7702Transaction{} -> decodeRLPInteger "nonce" 8 n
    _ -> uint "nonce" n
  gasLimit <- fromIntegral <$> decodeRLPInteger "gasLimit" 8 gas
  toAddr <- case dest of
    BS bytes | BS.null bytes -> case txtype of
      EIP4844Transaction{} -> Left "blob transaction cannot create a contract"
      EIP7702Transaction{} -> Left "set-code transaction cannot create a contract"
      _ -> pure Nothing
    _ -> Just <$> address "to" dest
  value <- uint "value" amount
  txdata <- case input of
    BS bytes -> Right bytes
    _ -> Left "data: expected bytes"
  accessList <- list "accessList" accessEntry access
  pure Transaction{..}

accessEntry :: RLP -> Either String AccessListEntry
accessEntry (List [addr, keys]) =
  AccessListEntry <$> address "access list address" addr
                  <*> list "storageKeys" (fixed "storage key" 32) keys
accessEntry _ = Left "Access list entry: expected [address, storageKeys]"

authorization :: RLP -> Either String Authorization
authorization (List [cid, addr, n, parity, sigR, sigS]) =
  Authorization <$> uint "authorization chainId" cid
                <*> address "authorization address" addr
                <*> (fromIntegral <$> decodeRLPInteger "authorization nonce" 8 n)
                <*> (fromIntegral <$> decodeRLPInteger "authorization yParity" 1 parity)
                <*> uint "authorization r" sigR
                <*> uint "authorization s" sigS
authorization _ = Left "Authorization: expected 6 fields"

list :: String -> (RLP -> Either String a) -> RLP -> Either String [a]
list _ parse (List fields) = traverse parse fields
list field _ _ = Left (field <> ": expected list")

address :: String -> RLP -> Either String Addr
address field item = fromIntegral <$> fixed field 20 item

fixed :: String -> Int -> RLP -> Either String W256
fixed _ size (BS bytes) | BS.length bytes == size = Right $! word bytes
fixed field size _ = Left (field <> ": expected " <> show size <> " bytes")

uint :: String -> RLP -> Either String W256
uint field = decodeRLPInteger field 32

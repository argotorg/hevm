-- | Amsterdam system call parameters and execution-layer requests (EIP-7685).
module EVM.Requests
  ( systemAddress, systemTransactionGas
  , beaconRootsAddress, historyStorageAddress
  , withdrawalRequestAddress, consolidationRequestAddress
  , builderDepositContractAddress, builderExitContractAddress
  , depositContractAddress, depositEventSignatureHash
  , parseDepositRequests, executionRequests, requestsHash, validateRequestsHash
  ) where

import Control.Monad (forM_, unless)
import Crypto.Hash (Digest, SHA256, hash)
import Data.ByteArray qualified as BA
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Word (Word64)

import EVM.Commitments (ConcreteLog(..))
import EVM.Types (Addr, W256, word)

systemAddress :: Addr
systemAddress = 0xfffffffffffffffffffffffffffffffffffffffe

systemTransactionGas :: Word64
systemTransactionGas = 30000000

-- Unchecked calls before transactions, in this order (EIP-4788, EIP-2935).
beaconRootsAddress, historyStorageAddress :: Addr
beaconRootsAddress = 0x000f3df6d732807ef1319fb7b8bb8522d0beac02
historyStorageAddress = 0x0000f90827f1c53a10cb7a02335b175320002935

-- Checked calls after withdrawals and deposit parsing (EIPs 7002, 7251, 8282).
withdrawalRequestAddress, consolidationRequestAddress :: Addr
withdrawalRequestAddress = 0x00000961ef480eb55e80d19ad83579a64c007002
consolidationRequestAddress = 0x0000bbddc7ce488642fb579f8b00f3a590007251

builderDepositContractAddress, builderExitContractAddress :: Addr
builderDepositContractAddress = 0x0000bff46984e3725691fa540a8c7589300d8282
builderExitContractAddress = 0x000064d678505ad48f8ccb093bc65613800e8282

depositContractAddress :: Addr
depositContractAddress = 0x00000000219ab540356cbb839cbe05303d7705fa

depositEventSignatureHash :: W256
depositEventSignatureHash = 0x649bbc62d0e31342afea4e5cd82d4049e7e1ee912fc0889aa790803be39038c5

-- | EIP-6110. Supply transaction receipt logs in chronological order.
-- Only a matching emitter and first topic make malformed data a block error.
parseDepositRequests :: [ConcreteLog] -> Either String ByteString
parseDepositRequests logs = BS.concat <$> traverse extractDepositData
  [ bytes
  | ConcreteLog addr (topic:_) bytes <- logs
  , addr == depositContractAddress, topic == depositEventSignatureHash
  ]

-- Check the full ABI words, offsets first, before stripping the framing.
-- Padding is not checked; amount and index are already little-endian.
extractDepositData :: ByteString -> Either String ByteString
extractDepositData bytes = do
  unless (BS.length bytes == 576) $ Left "Invalid deposit event data length"
  forM_ (zip [0,32..] fields) $ \(pos, (name, offset, _)) ->
    unless (wordAt pos == fromIntegral offset) $
      Left ("Invalid " <> name <> " offset in deposit log")
  forM_ fields $ \(name, offset, size) ->
    unless (wordAt offset == fromIntegral size) $
      Left ("Invalid " <> name <> " size in deposit log")
  pure $ BS.concat [BS.take size (BS.drop (offset + 32) bytes) | (_, offset, size) <- fields]
  where
    wordAt pos = word (BS.take 32 (BS.drop pos bytes))
    fields =
      [ ("pubkey", 160, 48)
      , ("withdrawal credentials", 256, 32)
      , ("amount", 320, 8)
      , ("signature", 384, 96)
      , ("index", 512, 8)
      ]

-- | Prefix each nonempty payload once, in type order. The four checked
-- system calls must have succeeded; their return bytes are opaque to the EL.
executionRequests :: ByteString -> ByteString -> ByteString -> ByteString -> ByteString -> [ByteString]
executionRequests deposits withdrawals consolidations builderDeposits builderExits =
  [ BS.cons tag payload
  | (tag, payload) <-
      [ (0, deposits), (1, withdrawals), (2, consolidations)
      , (3, builderDeposits), (4, builderExits)
      ]
  , not (BS.null payload)
  ]

-- | EIP-7685 commits to the ordered, type-prefixed requests, omitting
-- entries without request data. Empty blocks commit to SHA-256 of "".
requestsHash :: [ByteString] -> W256
requestsHash requests = word $ sha256 $ BS.concat [sha256 r | r <- requests, BS.length r > 1]
  where
    sha256 :: ByteString -> ByteString
    sha256 bytes = BA.convert (hash bytes :: Digest SHA256)

-- | Compare the block header with the requests derived from execution.
validateRequestsHash :: W256 -> [ByteString] -> Either String ()
validateRequestsHash expected requests =
  unless (actual == expected) $
    Left ("Invalid requests hash: expected " <> show expected <> ", got " <> show actual)
  where actual = requestsHash requests

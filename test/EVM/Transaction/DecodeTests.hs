module EVM.Transaction.DecodeTests (tests) where

import Control.Monad (forM_)
import Data.Bits (bit)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.RLP
import EVM.Test.Helpers (hex)
import EVM.Transaction
import EVM.Transaction.Decode

tests :: TestTree
tests = testGroup "Transaction wire decoding"
  [ testCase "EIP-155 signed example" $ do
      let raw = hex "f86c098504a817c800825208943535353535353535353535353535353535353535\
                    \880de0b6b3a76400008025a028ef61340bd939bc2195fe537567866003e1a15d3\
                    \c71ff63e1590620aa636276a067cbe9d8997f761aecb703304b3800ccf555c9f3\
                    \dc64214b297fb1966a3b6d83"
      tx <- either assertFailure pure (decodeRLP raw >>= decodeTransaction)
      tx.chainId @?= 1
      tx.v @?= 37
      sender tx @?= Just 0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f
      encodeTransaction tx @?= raw
  , testCase "signed block items preserve order, duplicates and field widths" $ do
      let entries = [AccessListEntry 2 [1,0,1], AccessListEntry 2 [], AccessListEntry 0 [maxBound]]
          auth = Authorization maxBound 0 maxBound maxBound maxBound maxBound
          caps = FeeCaps 3 7
          base = emptyTransaction{gasLimit = maxBound, value = maxBound, txdata = "\x00\x80", nonce = 2}
          legacy = base{txtype = LegacyTransaction 4}
          creation = base{accessList = entries, chainId = bit 64 - 1}
          call = creation{toAddr = Just 0}
      forM_ [ legacy{v = 27, chainId = 0}
            , legacy{v = 35, chainId = bit 64 + 1}
            , creation{txtype = AccessListTransaction 5}
            , creation{txtype = EIP1559Transaction caps}
            , call{txtype = EIP4844Transaction caps 9 [bit 248 + 1, bit 248]}
            , call{txtype = EIP7702Transaction caps [auth, Authorization 0 2 0 1 1 1, auth]}
            ] $ \tx -> do
        let signed = sign 1 tx
            bytes = encodeTransaction signed
            item = case tx.txtype of
              LegacyTransaction{} -> decodeRLP bytes
              _ -> Right (BS bytes)
        (item >>= decodeTransaction) @?= Right signed
  , testCase "reject wrong envelopes, unsigned payloads and malformed inner RLP" $ do
      let legacy = replicate 9 zero
      forM_ [BS mempty, BS (rlpList legacy), typed 0 legacy, typed 5 feeMarket,
             List (take 6 legacy), List (zero : legacy), typed 2 (take 9 feeMarket),
             typed 1 feeMarket, typed 4 feeMarket, BS (hex "02"), BS (hex "0280"),
             BS (hex "02c28101"), BS (BS.cons 2 (rlpList feeMarket <> "\x00"))] reject
  , testCase "reject wrong kinds, padded integers and overflows before narrowing" $ do
      forM_ [0,1,2,3,4,6,9,10,11] $ \i ->
        forM_ [List [], BS "\x00", BS "\x00\x01", oversized 32] $ \bad ->
          reject (typed 2 (replace i bad feeMarket))
      forM_ [0,4] $ \i -> reject (typed 2 (replace i (oversized 8) feeMarket))
      forM_ [19,21] $ \n -> reject (typed 2 (replace 5 (sized n) feeMarket))
      reject (typed 2 (replace 7 (List []) feeMarket))
      reject (typed 4 (replace 1 (oversized 8) setCode))
  , testCase "access list entries and keys have fixed shape" $
      forM_ [zero, List [zero], List [List [addr]], List [List [addr, zero]],
             List [List [sized 19, List []]], List [List [addr, List [sized 31]]],
             List [List [addr, List [sized 33]]]] $ \bad ->
        reject (typed 2 (replace 8 bad feeMarket))
  , testCase "reject network-wrapped blobs, malformed hashes and forbidden creation" $ do
      let blob = common <> [zero, List [sized 32]] <> signature
          sidecars = replicate 3 (List [])
      reject (typed 3 (List blob : sidecars))
      reject (typed 3 (List blob : rlpWord256 1 : sidecars))
      reject (typed 3 (replace 5 zero blob))
      reject (typed 4 (replace 5 zero setCode))
      forM_ [zero, List [sized 31], List [sized 33]] $ \bad -> reject (typed 3 (replace 10 bad blob))
  , testCase "reject malformed authorizations but preserve skippable tuples" $ do
      forM_ [zero, List [zero], List [List (drop 1 authFields)]] $ \bad -> reject (typed 4 (replace 9 bad setCode))
      forM_ [(0, oversized 32), (1, sized 19), (2, oversized 8), (3, oversized 1),
             (4, oversized 32), (5, oversized 32), (2, BS "\x00")] $ \(i, bad) ->
        reject (typed 4 (replace 9 (List [List (replace i bad authFields)]) setCode))
      let auths fields = authorizations . (.txtype) <$> decodeTransaction (typed 4 fields)
      auths setCode @?= Right [Authorization 0 0 0 0 0 0]
      auths (replace 9 (List []) setCode) @?= Right []
  ]
  where
    zero = BS mempty
    sized n = BS (BS.replicate n 0)
    oversized n = BS (BS.cons 1 (BS.replicate n 0))
    addr = sized 20
    signature = replicate 3 zero
    common = replicate 5 zero <> [addr, zero, zero, List []]
    feeMarket = common <> signature
    authFields = [zero, addr, zero, zero, zero, zero]
    setCode = common <> [List [List authFields]] <> signature
    typed tag = BS . BS.cons tag . rlpList
    replace i x xs = take i xs <> [x] <> drop (i + 1) xs
    reject item = assertBool ("accepted " <> show item) (isLeft (decodeTransaction item))

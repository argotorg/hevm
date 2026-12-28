module EVM.BlobTests (tests) where

import Data.Either (isLeft)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.Blob

tests :: TestTree
tests = testGroup "Blobs"
  [ testCase "EIP-4844 integer series follows the active schedule" $ do
      blobBaseFee osakaBlobSchedule 0 @?= Right 1
      blobBaseFee osakaBlobSchedule 100000000 @?= Right 470442149
  , testCase "EIP-7918 target and strict reserve threshold" $ do
      let excess = calcExcessBlobGas osakaBlobSchedule
      excess 0 (5 * gasPerBlob) maxBound @?= Right 0
      excess 0 (6 * gasPerBlob) 16 @?= Right 0
      excess 0 (6 * gasPerBlob) 17 @?= Right (2 * gasPerBlob)
      excess (6 * gasPerBlob) gasPerBlob maxBound @?= Right (6 * gasPerBlob + 43690)
      excess (7 * gasPerBlob) 0 16 @?= Right gasPerBlob
      excess (7 * gasPerBlob) 0 17 @?= Right (7 * gasPerBlob)
  , testCase "EIP-7918 devnet-4 transition uses the new fraction for the parent" $ do
      -- execution-specs test_reserve_price_at_transition
      let increase = BlobSchedule 21 32 17527006
      calcExcessBlobGas increase 0x125bf5f (19 * gasPerBlob) 0x32 @?= Right 0x132cf5f
      blobBaseFee increase 0x132cf5f @?= Right 3
  , testCase "Reject malformed schedules and arithmetic overflow" $ do
      assertBool "zero fraction" $ isLeft (blobBaseFee (BlobSchedule 6 9 0) 1)
      assertBool "target exceeds max" $ isLeft (calcExcessBlobGas (BlobSchedule 10 9 1) 0 0 0)
      assertBool "gas limit" $ isLeft (calcExcessBlobGas (BlobSchedule 6 maxBound 1) 0 0 0)
      assertBool "excess + used" $ isLeft (calcExcessBlobGas osakaBlobSchedule maxBound 1 0)
      assertBool "price" $ isLeft (blobBaseFee osakaBlobSchedule maxBound)
  ]

module EVM.StateGasTests (tests) where

import Test.Tasty
import Test.Tasty.HUnit

import EVM.StateGas

tests :: TestTree
tests = testGroup "State gas"
  [ testCase "charge across the reservoir boundary or fail atomically" $ do
      let meter = open 4000
      charge 4001 0 meter @?= Nothing
      charge 4002 1 meter @?= Nothing
      Just (gas, m) <- pure (charge 4001 1 meter)
      (gas, m.left, m.spill) @?= (0, 0, 1)
      credit 4001 m @?= (1, meter)
      Just (remaining, full) <- pure (charge maxBound maxBound meter)
      (remaining, full.left, full.spill) @?= (4000, 0, maxBound - 4000)
  , testCase "refund spill first; protect committed state on rollback" $ do
      Just (gas, m) <- pure (charge 120 300 (open 50))
      gas @?= 230
      let (paid, m') = credit 60 m
      (paid, m'.spill, m'.left) @?= (60, 10, 0)
      let baseline = commit m'
      Just (_, sub) <- pure (charge 40 290 baseline)
      restore sub @?= (40, baseline)
      settle 450 0 0 290 baseline @?= Settlement 160 100 60
  , testCase "a child can release state paid for by its caller" $ do
      Just (_, parent) <- pure (charge 110 100 (open 80))
      let (paid, sub) = credit 110 (child parent)
      paid @?= 0
      sub.left @?= 110
      merge parent sub @?= (30, open 80)
      restore sub @?= (0, child parent)
  , testCase "child spill is refundable by the parent" $ do
      let m = open 30
      Just (0, sub) <- pure (charge 100 70 (child m))
      let (paid, merged) = merge m sub
      paid @?= 0
      credit 100 merged @?= (70, m)
  , testCase "refund cap and calldata floor do not discount block gas" $ do
      Just (gas, m) <- pure (charge 140000 200000 (open 130000))
      settle 430000 0 100000 gas m @?= Settlement 192000 100000 140000
      settle 430000 200000 100000 gas m @?= Settlement 200000 200000 140000
  ]

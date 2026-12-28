module EVM.TransferTests (tests) where

import Control.Monad.ST (stToIO)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, makeVm, recordTransfer, resolveLog)
import EVM.Commitments (ConcreteLog(..), concreteLog)
import EVM.Expr qualified as Expr
import EVM.Types

self, recipient :: Expr EAddr
self = LitAddr 0xaa
recipient = LitAddr 0xbb

tests :: TestTree
tests = testGroup "Amsterdam transfers"
  [ testCase "symbolic transfers survive substitution, but not self or zero" $ do
      vm <- stToIO $ makeVm @Symbolic (defaultVMOpts @Symbolic)
      let logs = (recordTransfer recipient self TxValue vm).logs
          replay n = concatMap (resolveLog . Expr.substWord TxValue (Lit n)) logs
      logs @?= [TransferLog recipient self TxValue]
      replay 0 @?= []
      traverse concreteLog (replay 1) @?= Right [event 0xbb 0xaa 1]
      resolveLog (TransferLog self self TxValue) @?= []
  ]
  where
    event a b value = ConcreteLog 0xfffffffffffffffffffffffffffffffffffffffe
      [0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef,a,b]
      (word256Bytes value)

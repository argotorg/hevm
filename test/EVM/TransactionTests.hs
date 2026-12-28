module EVM.TransactionTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Data.Bits (bit)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust)
import Data.Set qualified as Set
import Test.Tasty
import Test.Tasty.HUnit

import EVM qualified
import EVM.Blob (gasPerBlob)
import EVM.Effects qualified as Effects
import EVM.Fetch qualified as Fetch
import EVM.RLP (rlpList)
import EVM.Stepper qualified as Stepper
import EVM.FeeSchedule
import EVM.Sign qualified as Sign
import EVM.Transaction
import EVM.Types

context :: TxContext
context = TxContext
  { chainId = 1
  , schedule = feeSchedule
  , maxCodeSize = EVM.amsterdamCodeSize
  , baseFee = 7
  , blobPrice = 2
  , gasAvailable = 30000000
  , blobGasAvailable = 21 * gasPerBlob
  }

tests :: TestTree
tests = testGroup "Transaction admission"
  [ testCase "reserve at the caps and charge the effective prices" $ do
      let tx = transfer{txtype = EIP4844Transaction caps 5 [bit 248]}
          required = 21000 * 10 + 5 * fromIntegral gasPerBlob
      check context (required - 1) tx @?= Left InsufficientFunds
      case check context required tx of
        Left err -> assertFailure (show err)
        Right checked -> do
          checked.price @?= 8
          checked.tip @?= 1
          checked.blobCharge @?= 2 * fromIntegral gasPerBlob
          checked.blobGas @?= gasPerBlob
      check context maxBound tx{value = maxBound} @?= Left InsufficientFunds
      check context maxBound tx{txtype = EIP4844Transaction caps maxBound [bit 248]}
        @?= Left InsufficientFunds
  , testCase "per-transaction and block blob limits are independent" $ do
      let blob n = transfer{txtype = EIP4844Transaction caps 2 (replicate n (bit 248))}
      fmap (.blobGas) (check context maxBound (blob 6)) @?= Right (6 * gasPerBlob)
      check context maxBound (blob 7) @?= Left TooManyBlobs
      check context{blobGasAvailable = gasPerBlob - 1} maxBound (blob 1) @?= Left BlockBlobGasExceeded
      check context maxBound (blob 0) @?= Left MissingBlobs
      check context maxBound transfer{txtype = EIP4844Transaction caps 2 [bit 249]} @?= Left WrongBlobVersion
      check context maxBound transfer{txtype = EIP4844Transaction caps 1 [bit 248]} @?= Left BlobFeeBelowBase
  , testCase "invalid authorizations still count towards intrinsic gas" $ do
      let auth = Authorization 1 0 0 2 0 0
          setCode = transfer{txtype = EIP7702Transaction caps [auth,auth]}
      check context maxBound transfer{txtype = EIP7702Transaction caps []} @?= Left EmptyAuthorizations
      check context maxBound setCode{gasLimit = 70999} @?= Left IntrinsicGasTooLow
      fmap (.intrinsicGas) (check context maxBound setCode{gasLimit = 71000}) @?= Right 71000
      forM_ [(setCode,SetCodeCreation), (transfer{txtype = EIP4844Transaction caps 2 [bit 248]},BlobCreation)] $
        \(tx, expected) -> check context maxBound tx{gasLimit = 200000, toAddr = Nothing} @?= Left expected
  , testCase "admission checks floor, cap, nonce, chain and fee bounds" $ do
      check context maxBound transfer{txdata = "\x00", gasLimit = 21009} @?= Left BelowDataFloor
      check context maxBound transfer{gasLimit = bit 24 + 1} @?= Left GasLimitTooHigh
      check context maxBound transfer{nonce = bit 64 - 1} @?= Left NonceTooHigh
      check context maxBound transfer{nonce = 1} @?= Left (NonceMismatch Prelude.GT)
      check context maxBound transfer{chainId = 2} @?= Left WrongChain
      check context maxBound transfer{txtype = EIP1559Transaction (FeeCaps 11 10)} @?= Left PriorityAboveMax
      check context maxBound transfer{txtype = LegacyTransaction 6} @?= Left FeeBelowBase
  , testCase "revert preserves authorization, nonce and capped refund but not value or logs" $ do
      let auth = authorize 2 1 0 42
          tx = transfer{txtype = EIP7702Transaction caps [auth], gasLimit = 100000,
                        toAddr = Just signer, value = 99}
          -- LOG0 followed by REVERT.
          accounts = Map.fromList [(LitAddr signer, funded 1), (LitAddr 42, runtime "\x5f\x5f\xa0\x5f\x5f\xfd")]
      vm <- begin accounts tx
      vm.state.callEnv.contract @?= LitAddr signer
      vm.state.callEnv.codeContract @?= LitAddr 42
      assertBool "implementation warm" $ Set.member (LitAddr 42) vm.tx.subState.accessedAddresses
      result <- execute vm
      case result.result of
        Just (VMFailure Revert{}) -> pure ()
        other -> assertFailure (show other)
      let updated = result.env.contracts Map.! LitAddr signer
          spent = 46000 + 4 * 2 + 375
          billed = spent - spent `div` 5
      delegationTarget updated @?= Just 42
      updated.nonce @?= Just 1
      updated.balance @?= Lit 1
      result.logs @?= []
      result.tx.authorizationRefund @?= 12500
      EVM.chargedGas result.tx result.state.gas @?= billed
      (result.env.contracts Map.! payer).balance @?= Lit (funds - 8 * fromIntegral billed)
  , testCase "self-sponsored tuples run in order after paying for the transaction" $ do
      let auths = [authorize 1 0 0 42, authorize 1 0 1 43, authorize 1 1 2 0]
          tx = transfer{txtype = EIP7702Transaction caps auths, gasLimit = 100000}
      vm <- begin mempty tx
      let updated = vm.env.contracts Map.! payer
      updated.nonce @?= Just 3
      delegationTarget updated @?= Nothing
      assertBool "cleared" $ EVM.codeEmpty updated
      vm.tx.authorizationRefund @?= 25000
  , testCase "warm on recovery, even when nonce or code disqualifies the authority" $ do
      let auths = [authorize 2 1 2 42, authorize 3 1 0 43, authorize 4 2 0 44, authorize 5 0 maxBound 45]
          tx = transfer{txtype = EIP7702Transaction caps auths, gasLimit = 125000}
      vm <- begin (Map.singleton (address 3) (runtime "\x00")) tx
      let warm k = Set.member (address k) vm.tx.subState.accessedAddresses
      map warm [2..5] @?= [True, True, False, False]
      vm.tx.authorizationRefund @?= 0
      assertBool "skipped authority not created" $ Map.notMember (address 2) vm.env.contracts
  , testCase "blob fee is not refunded on revert" $ do
      let tx = transfer{txtype = EIP4844Transaction caps 5 [bit 248], gasLimit = 30000, value = 1}
      vm <- begin (Map.singleton (LitAddr 42) (runtime "\x5f\x5f\xfd")) tx
      result <- execute vm
      let expected = funds - 21004 * 8 - 2 * fromIntegral gasPerBlob
      (result.env.contracts Map.! payer).balance @?= Lit expected
      (result.env.contracts Map.! LitAddr 42).balance @?= Lit 0
  ]
  where
    funds = 10000000
    address k = LitAddr (fromJust (Sign.deriveAddr k))
    payer = address 1
    signer = fromJust (Sign.deriveAddr 2)
    runtime = EVM.initialContract . RuntimeCode . ConcreteRuntimeCode
    funded amount = (newAccount :: Contract){balance = Lit amount}
    authorize k chain n target =
      let tuple = Authorization chain target n 0 0 0
          msg = "\x05" <> rlpList (authorizationFields tuple)
          (v,r,s) = Sign.sign (keccak' msg) k
      in Authorization chain target n (v - 27) r s
    begin extra tx = do
      let accounts = Map.insert payer (funded funds) extra
      checked <- either (assertFailure . show) pure (validateTransaction context accounts (sign 1 tx))
      vm <- stToIO (EVM.makeVm (transactionOptions checked accounts EVM.defaultVMOpts))
      pure $ initCheckedTx checked vm{env = vm.env{contracts = accounts}}
    execute vm = Effects.runApp $ Stepper.interpret Fetch.noRpcConcreteFetcher vm Stepper.runFully
    caps = FeeCaps 1 10
    transfer = emptyTransaction{gasLimit = 21000, txtype = EIP1559Transaction caps, toAddr = Just 42}
    check :: TxContext -> W256 -> Transaction -> Either TxError CheckedTx
    check ctx balance tx = validateTransaction ctx (Map.singleton payer (funded balance)) (sign 1 tx)

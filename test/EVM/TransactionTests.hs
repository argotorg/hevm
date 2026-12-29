module EVM.TransactionTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Data.Bits (bit)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust)
import Data.Set qualified as Set
import Test.Tasty
import Test.Tasty.HUnit

import EVM qualified
import EVM.Blob (gasPerBlob)
import EVM.Concrete qualified as Concrete
import EVM.Effects qualified as Effects
import EVM.Fetch qualified as Fetch
import EVM.RLP (rlpList)
import EVM.Stepper qualified as Stepper
import EVM.FeeSchedule
import EVM.Sign qualified as Sign
import EVM.StateGas qualified as StateGas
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
  , stateGasAvailable = 30000000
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
  , testCase "EIP-2780 self, distinct recipient and creation boundaries" $ do
      forM_ [0, 1] $ \amount -> do
        let self = transfer{toAddr = Just (fromJust (Sign.deriveAddr 1)), value = amount} :: Transaction
            callBase = if amount == 0 then 15000 else 21000
        boundary self 12000 12000
        check context (12000 * 10 + amount - 1) self{gasLimit = 12000} @?= Left InsufficientFunds
        boundary transfer{value = amount} callBase callBase
        boundary transfer{toAddr = Nothing, value = amount} 24000 24000
  , testCase "only the recovered fee payer gets the self-transfer price" $ do
      let tx = transfer{toAddr = Just signer, value = 1, gasLimit = 12000}
          accounts = Map.fromList [(payer, funded funds), (LitAddr signer, funded 120001)]
      validateTransaction context accounts (sign 1 tx) @?= Left IntrinsicGasTooLow
      fmap (.origin) (validateTransaction context accounts (sign 2 tx)) @?= Right signer
  , testCase "EIP-7976 charges 4/16 intrinsically and floors all bytes at 64" $ do
      boundary transfer{txdata = "\x00\xff\x00"} 15024 15192
      forM_ [(32, 2), (33, 4)] $ \(n, wordCost) -> do
        let create = transfer{toAddr = Nothing, value = 1, txdata = BS.replicate n 1}
        boundary create (24000 + 16 * fromIntegral n + wordCost) (24000 + 64 * fromIntegral n)
  , testCase "EIP-7981 duplicate recipients and keys count on both sides" $ do
      let entries = [AccessListEntry 42 [7,7], AccessListEntry 42 [7]]
          listed = transfer{accessList = entries}
          base = 15000 + 2 * 1280 + 3 * 2048
          intrinsic = base + 2 * 2900 + 3 * 2000
      boundary listed intrinsic base
      forM_ [(0, 4), (1, 16)] $ \(byte, price) ->
        boundary listed{txdata = BS.replicate 256 byte} (intrinsic + 256 * price) (base + 256 * 64)
  , testCase "invalid authorizations still count towards intrinsic gas only" $ do
      let auth = Authorization 1 0 0 2 0 0
          setCode n = transfer{txtype = EIP7702Transaction caps (replicate n auth)}
      check context maxBound (setCode 0) @?= Left EmptyAuthorizations
      boundary (setCode 1) 22816 15000
      boundary (setCode 2) 30632 15000
      forM_ [(setCode 2,SetCodeCreation), (transfer{txtype = EIP4844Transaction caps 2 [bit 248]},BlobCreation)] $
        \(tx, expected) -> check context maxBound tx{gasLimit = 200000, toAddr = Nothing} @?= Left expected
  , testCase "EIP-8037 splits gas above the execution cap and reserves the full fee" $ do
      let cap = bit 24
          total = bit 32 - 1
          ctx = context{gasAvailable = cap, stateGasAvailable = total}
      forM_ [cap - 1, cap, cap + 1, total] $ \limit -> do
        let tx = transfer{gasLimit = limit}
            required = fromIntegral limit * 10
        check ctx (required - 1) tx @?= Left InsufficientFunds
        checked <- either (assertFailure . show) pure (check ctx required tx)
        let opts = transactionOptions checked mempty EVM.defaultVMOpts
        checked.reservoir @?= limit - min cap limit
        opts.gas @?= min cap limit - 15000
        opts.gaslimit @?= limit
        opts.stateGas @?= checked.reservoir
        check ctx{gasAvailable = min cap limit - 1} maxBound tx @?= Left BlockGasExceeded
        check ctx{stateGasAvailable = limit - 1} maxBound tx @?= Left BlockGasExceeded
      check ctx maxBound transfer{gasLimit = total + 1} @?= Left GasLimitTooHigh
  , testCase "EIP-8037 the reservoir cannot fund intrinsic gas or the floor" $ do
      let tx = transfer{gasLimit = 20000000}
          -- 15000 + 4180 + 4139 * 4048 + 841 * 4 = 2^24.
          listed n = tx{accessList = [AccessListEntry 42 (replicate 4139 0)], txdata = BS.replicate n 0}
          plain n = tx{txdata = BS.replicate n 0}
      fmap (.intrinsicGas) (check context maxBound (listed 841)) @?= Right (bit 24)
      check context maxBound (listed 842) @?= Left IntrinsicGasTooLow
      fmap (.dataFloor) (check context maxBound (plain 261909)) @?= Right (bit 24 - 40)
      check context maxBound (plain 261910) @?= Left IntrinsicGasTooLow
  , testCase "chain, signature and static checks precede intrinsic gas" $ do
      let cheap = transfer{gasLimit = 0}
          invalid = cheap{nonce = bit 64 - 1} :: Transaction
          large = transfer{gasLimit = bit 32, txtype = EIP1559Transaction (FeeCaps 11 10)}
          legacy = transfer{txtype = LegacyTransaction 7, v = 35 + bit 65, chainId = bit 64}
      check context maxBound transfer{chainId = 2} @?= Left WrongChain
      validateTransaction context mempty legacy @?= Left InvalidSignature
      validateTransaction context mempty invalid{chainId = 2} @?= Left WrongChain
      validateTransaction context mempty invalid @?= Left InvalidSignature
      check context maxBound invalid @?= Left NonceTooHigh
      check context{maxCodeSize = 1} maxBound large{toAddr = Nothing, txdata = "abc"} @?= Left InitCodeTooLarge
      check context maxBound large @?= Left GasLimitTooHigh
      check context maxBound large{gasLimit = 0} @?= Left PriorityAboveMax
      check context maxBound cheap{txtype = EIP4844Transaction caps 0 []} @?= Left MissingBlobs
      check context maxBound cheap{txtype = EIP7702Transaction caps []} @?= Left EmptyAuthorizations
  , testCase "intrinsic, block capacity, prices and sender checks run in order" $ do
      let tx = transfer{nonce = 1, txtype = EIP4844Transaction (FeeCaps 1 6) 1 [bit 248]}
          full = context{blobGasAvailable = 0}
      check full 0 tx{gasLimit = 0} @?= Left IntrinsicGasTooLow
      check full{stateGasAvailable = 0} 0 tx @?= Left BlockGasExceeded
      check full 0 tx @?= Left BlockBlobGasExceeded
      check context 0 tx @?= Left FeeBelowBase
      check context{baseFee = 6} 0 tx @?= Left BlobFeeBelowBase
      check context{baseFee = 6, blobPrice = 1} 0 tx @?= Left (NonceMismatch Prelude.GT)
      check context maxBound transfer{txtype = LegacyTransaction 6} @?= Left FeeBelowBase
  , testCase "revert preserves authorization, nonce and state charge but not value or logs" $ do
      let auth = authorize 2 1 0 42
          tx = transfer{txtype = EIP7702Transaction caps [auth], gasLimit = 100000,
                        toAddr = Just signer, value = 99}
          -- LOG0 followed by REVERT.
          accounts = Map.fromList [(LitAddr signer, funded 1), (LitAddr 42, runtime "\x5f\x5f\xa0\x5f\x5f\xfd")]
      checked <- either (assertFailure . show) pure (check context funds tx)
      vm <- begin accounts tx
      vm.state.gas @?= tx.gasLimit - checked.intrinsicGas - 35190 - 3000
      vm.state.callEnv.contract @?= LitAddr signer
      vm.state.callEnv.codeContract @?= LitAddr 42
      assertBool "implementation warm" $ Set.member (LitAddr 42) vm.tx.subState.accessedAddresses
      result <- execute vm
      case result.result of
        Just (VMFailure Revert{}) -> pure ()
        other -> assertFailure (show other)
      let updated = result.env.contracts Map.! LitAddr signer
          billed = checked.intrinsicGas + 35190 + 3000 + 4 * 2 + 375
      delegationTarget updated @?= Just 42
      updated.nonce @?= Just 1
      updated.balance @?= Lit 1
      result.logs @?= []
      usedState result @?= 35190
      result.state.gas @?= tx.gasLimit - billed
      (result.env.contracts Map.! payer).balance @?= Lit (funds - 8 * fromIntegral billed)
  , testCase "self-sponsored tuples run in order after paying for the transaction" $ do
      let auths = [authorize 1 0 0 42, authorize 1 0 1 43, authorize 1 1 2 0]
          tx = transfer{txtype = EIP7702Transaction caps auths, gasLimit = 100000}
      vm <- beginAt 35190 0 mempty tx
      ready vm
      vm.state.gas @?= 0
      vm.burned @?= 35190
      let updated = vm.env.contracts Map.! payer
      updated.nonce @?= Just 3
      delegationTarget updated @?= Nothing
      assertBool "cleared" $ EVM.codeEmpty updated
      usedState vm @?= 35190
      vm.state.reservoir.spill @?= 0
  , testCase "empty authority has a leaf but an absent fee recipient does not" $ do
      let tx = setCodeTx [authorize 2 1 0 43]
          prepare accounts = beginWith (\opts -> opts{gas = 9000, stateGas = 35190, coinbase = address 2}) accounts tx
      allocated <- prepare (Map.singleton (address 2) newAccount)
      ready allocated
      usedState allocated @?= 35190
      (allocated.env.contracts Map.! address 2).nonce @?= Just 1
      absent <- prepare mempty
      outOfGas absent (9000 + 35190) 183600
  , testCase "zero-value calls do not modify an allocated empty leaf" $ do
      result <- begin (Map.singleton (LitAddr 42) newAccount) transfer >>= execute
      assertBool "allocated recipient vanished" $ Map.member (LitAddr 42) result.env.contracts
      absent <- begin mempty transfer >>= execute
      assertBool "lookup created a recipient" $ Map.notMember (LitAddr 42) absent.env.contracts
  , testCase "warm on recovery, even when nonce or code disqualifies the authority" $ do
      let auths = [authorize 2 1 2 42, authorize 3 1 0 43, authorize 4 2 0 44,
                   authorize 5 0 maxBound 45, (authorize 6 1 0 46){yParity = 2}]
          tx = setCodeTx auths
      vm <- beginAt 0 0 (Map.singleton (address 3) (runtime "\x00")) tx
      ready vm
      let warm k = Set.member (address k) vm.tx.subState.accessedAddresses
      map warm [2..6] @?= [True, True, False, False, False]
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, LitAddr 42, address 2, address 3]
      vm.burned @?= 0
      assertBool "skipped authority not created" $ Map.notMember (address 2) vm.env.contracts
  , testCase "writes, new leaves and indicators are charged once each across clears" $ do
      let auths = [authorize 2 1 0 0, authorize 3 1 0 0, authorize 2 1 1 44,
                   authorize 3 1 1 45, authorize 3 1 2 0, authorize 3 1 3 46]
          existing = (delegated 43 :: Contract){storage = ConcreteStore (Map.singleton 7 8)}
      vm <- beginAt 18003 (183600 + 35190 - 3) (Map.singleton (address 2) existing) (setCodeTx auths)
      ready vm
      vm.state.gas @?= 0
      vm.burned @?= 18003
      vm.state.reservoir.left @?= 0
      vm.state.reservoir.spill @?= 0
      usedState vm @?= 183600 + 35190
      let a = vm.env.contracts Map.! address 2
          b = vm.env.contracts Map.! address 3
      (a.nonce, delegationTarget a, a.storage) @?= (Just 2, Just 44, existing.storage)
      (b.nonce, delegationTarget b) @?= (Just 4, Just 46)
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, LitAddr 42, address 2, address 3]
  , testCase "value pays the recipient write and an authorization creates the leaf only once" $ do
      let tx = (setCodeTx [authorize 2 1 0 43]){toAddr = Just signer, value = 1,
                 accessList = [AccessListEntry 43 [], AccessListEntry 44 []]}
      vm <- beginAt 100 (183600 + 35190) mempty tx
      ready vm
      vm.state.gas @?= 0
      vm.burned @?= 100
      usedState vm @?= 183600 + 35190
      (vm.env.contracts Map.! address 2).balance @?= Lit 1
      (vm.tx.txReversion Map.! address 2).balance @?= Lit 0
      vm.state.callEnv.codeContract @?= LitAddr 43
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, address 2, LitAddr 43]
  , testCase "a skipped authorization still warms the delegation target" $ do
      let tx = setCodeTx [authorize 2 1 1 45]
      vm <- beginAt 100 0 (Map.singleton (LitAddr 42) (delegated signer)) tx
      ready vm
      vm.state.gas @?= 0
      vm.state.callEnv.codeContract @?= address 2
      assertBool "skipped authority not created" $ Map.notMember (address 2) vm.env.contracts
  , testCase "authorization OOG stops at each charge before reading the recipient" $ do
      let tx = setCodeTx [authorize 2 1 0 43, authorize 3 1 0 44]
      forM_ [(183599, 0, 183599, 183600), (8999, 183600, 8999, 9000),
             (9000, 183600 + 35189, 35189, 35190)] $ \(gas, reservoir, left, cost) -> do
        vm <- beginAt gas reservoir mempty tx
        outOfGas vm left cost
        vm.state.reservoir @?= StateGas.open reservoir
        vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, address 2]
        assertBool "no new authority" $ Map.notMember (address 2) vm.env.contracts
  , testCase "a later authorization OOG undoes earlier writes but not sender setup" $ do
      let tx = setCodeTx [authorize 1 1 1 42, authorize 2 1 0 43]
      vm <- beginAt (35190 + 183599) 0 mempty tx
      outOfGas vm 183599 183600
      let senderAccount = vm.env.contracts Map.! payer
      (senderAccount.nonce, delegationTarget senderAccount) @?= (Just 1, Nothing)
      senderAccount.balance @?= Lit (funds - 8 * fromIntegral tx.gasLimit)
      (vm.env.contracts Map.! LitAddr 0).balance @?= Lit (fromIntegral tx.gasLimit)
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, address 2]
  , testCase "delegation OOG rolls back committed state and excludes the unfetched target" $ do
      let tx = (setCodeTx [authorize 2 1 0 43] :: Transaction){toAddr = Just signer}
      vm <- beginAt (9000 + 2999) (183600 + 35190 + 1) mempty tx
      outOfGas vm 2999 3000
      vm.state.reservoir @?= StateGas.open (183600 + 35190 + 1)
      usedState vm @?= 0
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, address 2]
      assertBool "designation rolled back" $ Map.notMember (address 2) vm.env.contracts
  , testCase "value OOG after authorization undoes committed spill and recipient creation" $ do
      let tx = (setCodeTx [authorize 1 1 1 43] :: Transaction){value = 1}
      vm <- beginAt (35190 + 183599) 0 mempty tx
      outOfGas vm 183599 183600
      vm.state.reservoir @?= StateGas.open 0
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, LitAddr 42]
      delegationTarget (vm.env.contracts Map.! payer) @?= Nothing
      assertBool "recipient not created" $ Map.notMember (LitAddr 42) vm.env.contracts
  , testCase "execution OOG preserves the new authority and its state charge" $ do
      let tx = (setCodeTx [authorize 2 1 0 43] :: Transaction){toAddr = Just signer}
      vm <- beginAt 12000 (183600 + 35190 + 1) (Map.singleton (LitAddr 43) (runtime "\x5f")) tx
      ready vm
      result <- execute vm
      outOfGas result 0 2
      result.state.reservoir.left @?= 1
      usedState result @?= 183600 + 35190
      let updated = result.env.contracts Map.! address 2
      (updated.nonce, delegationTarget updated) @?= (Just 1, Just 43)
  , testCase "delegating to a precompile ignores both native and stored code" $ do
      let accounts = Map.fromList [(LitAddr 42, delegated 4), (LitAddr 4, runtime "\xfe")]
      vm <- beginAt 100 0 accounts transfer{gasLimit = 30000, txdata = "abc"}
      ready vm
      vm.state.gas @?= 0
      vm.state.callEnv.codeContract @?= LitAddr 4
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, LitAddr 42, LitAddr 4]
      result <- execute vm
      case result.result of
        Just (VMSuccess output) -> output @?= ConcreteBuf ""
        other -> assertFailure (show other)
  , testCase "delegation stops after one hop" $ do
      let accounts = Map.fromList [(LitAddr 42, delegated 43), (LitAddr 43, delegated 44)]
      vm <- beginAt 3000 0 accounts transfer
      ready vm
      vm.state.callEnv.codeContract @?= LitAddr 43
      vm.tx.accountReads @?= Set.fromList [payer, LitAddr 0, LitAddr 42, LitAddr 43]
      result <- execute vm
      case result.result of
        Just (VMFailure (UnrecognizedOpcode 0xef)) -> pure ()
        other -> assertFailure (show other)
  , testCase "system calls resolve delegations without charging or reading the sender" $ do
      forM_ [(43, 3000), (4, 100)] $ \(target, cost) -> do
        vm <- stToIO $ EVM.makeVm (EVM.defaultVMOpts @Concrete)
          { contract = delegated target, address = LitAddr 42, origin = payer, caller = payer, gas = cost }
        result <- stToIO $ initSystemCall vm
        ready result
        result.state.gas @?= 0
        result.state.callEnv.codeContract @?= LitAddr target
        result.tx.accountReads @?= Set.fromList [LitAddr 42, LitAddr target]
        assertBool "system caller not created" $ Map.notMember payer result.env.contracts
  , testCase "recipient creation is conditional and outside the authorization commit" $ do
      let tx = transfer{value = 1, gasLimit = 300000}
          sponsored = (setCodeTx [authorize 1 1 1 43] :: Transaction){value = 1}
      vm <- beginAt 1 (35190 + 183599) mempty sponsored
      ready vm
      vm.state.gas @?= 0
      vm.burned @?= 1
      vm.state.reservoir.spill @?= 1
      usedState vm @?= 35190 + 183600
      let (credit, restored) = StateGas.restore vm.state.reservoir
      (credit, restored.left) @?= (1, 183599)
      delegationTarget (vm.tx.txReversion Map.! payer) @?= Just 43
      (vm.env.contracts Map.! LitAddr 42).balance @?= Lit 1
      free <- beginAt 0 0 mempty transfer
      ready free
      usedState free @?= 0
      nonceOnly <- beginAt 0 0 (Map.singleton (LitAddr 42) (newAccount :: Contract){nonce = Just 1}) tx
      ready nonceOnly
      usedState nonceOnly @?= 0
  , testCase "creation checks collisions and charges only a missing deployment leaf" $ do
      let tx = transfer{toAddr = Nothing, gasLimit = 300000, value = 7}
          target = Concrete.createAddress (fromJust (Sign.deriveAddr 1)) 0
      failed <- beginAt 183599 0 mempty tx
      outOfGas failed 183599 183600
      failed.tx.accountReads @?= Set.fromList [payer, LitAddr 0, target]
      assertBool "no deployment" $ Map.notMember target failed.env.contracts
      vm <- beginAt 183600 0 mempty tx
      ready vm
      vm.state.gas @?= 0
      vm.burned @?= 183600
      vm.state.reservoir.spill @?= 183600
      vm.tx.subState.createdContracts @?= Set.singleton target
      (vm.env.contracts Map.! target).balance @?= Lit 7
      prefunded <- beginAt 0 0 (Map.singleton target (funded 1)) tx
      ready prefunded
      (prefunded.env.contracts Map.! target).balance @?= Lit 8
      (prefunded.tx.txReversion Map.! target).balance @?= Lit 1
      blocked <- beginAt 1 2 (Map.singleton target (newAccount :: Contract){nonce = Just 1}) tx
      case blocked.result of
        Just (VMFailure AddressCollision) -> pure ()
        other -> assertFailure (show other)
      blocked.state.gas @?= 0
      blocked.state.reservoir @?= StateGas.open 2
      (blocked.env.contracts Map.! target).balance @?= Lit 0
      (blocked.env.contracts Map.! payer).nonce @?= Just 1
  , testCase "system calls commit writes without processing transaction deletions" $ do
      -- CREATE a child whose initcode executes ADDRESS; SELFDESTRUCT.
      let code = runtime "\x61\x30\xff\x5f\x52\x60\x02\x60\x1e\x5f\xf0\x50\x00"
          child = Concrete.createAddress 42 0
      vm <- stToIO $ EVM.makeVm (EVM.defaultVMOpts @Concrete)
        { contract = code, address = LitAddr 42, gas = 300000, gaslimit = 300000 }
      result <- stToIO (initSystemCall vm) >>= execute
      case result.result of
        Just VMSuccess{} -> pure ()
        other -> assertFailure (show other)
      result.tx.subState.selfdestructs @?= [child]
      (result.env.contracts Map.! child).nonce @?= Just 1
  , testCase "standalone VM setup does not charge for a fresh recipient" $ do
      vm <- stToIO $ EVM.makeVm (EVM.defaultVMOpts @Concrete)
        { origin = payer, caller = payer, address = LitAddr 42, value = Lit 1
        , gas = 7, stateGas = 9, otherContracts = [(payer, funded 1)] }
      let started = initTx vm
      ready started
      started.state.gas @?= 7
      started.state.reservoir @?= StateGas.open 9
      (started.env.contracts Map.! LitAddr 42).balance @?= Lit 1
  , testCase "blob deposit is not rolled back on a pre-dispatch failure" $ do
      let tx = transfer{txtype = EIP4844Transaction caps 5 [bit 248], gasLimit = 30000, value = 1}
      vm <- begin mempty tx
      outOfGas vm 9000 183600
      let expected = funds - 30000 * 8 - 2 * fromIntegral gasPerBlob
      (vm.env.contracts Map.! payer).balance @?= Lit expected
      (vm.env.contracts Map.! payer).nonce @?= Just 1
      assertBool "no transfer" $ Map.notMember (LitAddr 42) vm.env.contracts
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
    delegated target = runtime ("\xef\x01\x00" <> word160Bytes target)
    setCodeTx auths = transfer{txtype = EIP7702Transaction caps auths, gasLimit = 500000}
    funded amount = (newAccount :: Contract){balance = Lit amount}
    authorize k chain n target =
      let tuple = Authorization chain target n 0 0 0
          msg = "\x05" <> rlpList (authorizationFields tuple)
          (v,r,s) = Sign.sign (keccak' msg) k
      in Authorization chain target n (v - 27) r s
    ready :: VM Concrete -> Assertion
    ready vm = case vm.result of
      Nothing -> pure ()
      other -> assertFailure $ "expected a prepared frame, got " <> show other
    outOfGas vm left cost = do
      case vm.result of
        Just (VMFailure (OutOfGas actual needed)) -> (actual, needed) @?= (left, cost)
        other -> assertFailure (show other)
      vm.state.gas @?= 0
      vm.logs @?= []
    usedState vm = (StateGas.settle vm.tx.gaslimit 0 0 vm.state.gas vm.state.reservoir).stateGas
    begin = beginWith id
    -- Supply precise grants at the preparation boundary, independent of
    -- the signed envelope's intrinsic pricing and the execution cap.
    beginAt gas stateGas = beginWith (\opts -> opts{gas, stateGas})
    beginWith configure extra tx = do
      let accounts = Map.insert payer (funded funds) extra
      checked <- either (assertFailure . show) pure (validateTransaction context accounts (sign 1 tx))
      vm <- stToIO $ EVM.makeVm $ configure $ transactionOptions checked accounts EVM.defaultVMOpts
      stToIO $ initCheckedTx checked vm{env = vm.env{contracts = accounts}}
    execute vm = Effects.runApp $ Stepper.interpret Fetch.noRpcConcreteFetcher vm Stepper.runFully
    caps = FeeCaps 1 10
    transfer = emptyTransaction{gasLimit = 21000, txtype = EIP1559Transaction caps, toAddr = Just 42}
    check :: TxContext -> W256 -> Transaction -> Either TxError CheckedTx
    check ctx balance tx = validateTransaction ctx (Map.singleton payer (funded balance)) (sign 1 tx)
    boundary tx intrinsic floorGas = do
      let limit = max intrinsic floorGas
          below = if floorGas > intrinsic then BelowDataFloor else IntrinsicGasTooLow
      check context maxBound tx{gasLimit = limit - 1} @?= Left below
      checked <- either (assertFailure . show) pure (check context maxBound tx{gasLimit = limit})
      let opts = transactionOptions checked mempty EVM.defaultVMOpts
      opts.origin @?= payer
      checked.intrinsicGas @?= intrinsic
      opts.txdataFloorGas @?= floorGas
      opts.gas @?= limit - intrinsic

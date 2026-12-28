{-# LANGUAGE QuasiQuotes #-}
{-# LANGUAGE ImplicitParams #-}

module EVM.ConcreteExecution.ConcreteExecutionTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT, liftIO)
import Data.Bits (bit)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Functor ((<&>))
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing, mapMaybe)
import Data.String.Here
import Data.Text (Text)
import Data.Text qualified as T
import Data.Tree (flatten)
import Data.Vector qualified as V
import Data.Word (Word8, Word64)
import Optics.Core (set, (%))
import Witch (into)

import EVM.ABI
import EVM.Assembler (assemble, assembleBytes)
import EVM.Concrete qualified as Concrete
import EVM.ConcreteExecution.PrecompileTests qualified as PrecompileTests
import EVM.ConsoleLog (formatConsoleLog)
import EVM.Effects qualified as Effects
import EVM.Exec (vmForEthrunCreation)
import EVM.Expr (maybeLitByteSimp)
import EVM.Fetch qualified as Fetch
import EVM.Precompiled (execute)
import EVM.Solidity (solcRuntime)
import EVM.Stepper qualified
import EVM.SymExec
import EVM.Transaction (initTx)
import EVM.Types
import EVM qualified
import EVM (initialContract, makeVm, defaultVMOpts, traceForest)
import EVM.Test.Helpers
import Test.Tasty
import Test.Tasty.HUnit

type SourceCode = Text
type ContractName = Text
type FunctionName = Text
type Args = [AbiValue]
type ExecResult = Either EvmError (Expr Buf)

compileOneContract :: SourceCode -> ContractName -> IO ByteString
compileOneContract sourceCode contractName =
  solcRuntime contractName sourceCode <&> fromMaybe (internalError $ "Contract " <> (show contractName) <> " not present in the given source code")


-- | Set up and run a single contract call, returning the final VM state.
setupAndRunCall :: SourceCode -> ContractName -> FunctionName -> Args -> EVM.Stepper.Stepper Concrete a -> IO a
setupAndRunCall sourceCode contractName functionName abiArgs stepper = do
  runtimeCode <- compileOneContract sourceCode contractName
  let functionSignature = functionName <> "(" <> T.intercalate "," (map (abiTypeSolidity . abiValueType) abiArgs) <> ")"
  let callData = abiMethod functionSignature (AbiTuple $ V.fromList abiArgs)
  let contractWithCode = initialContract (RuntimeCode $ ConcreteRuntimeCode runtimeCode)
  initialVM <- stToIO $ makeVm $ defaultVMOpts
    { contract = contractWithCode
    , calldata = (ConcreteBuf callData, [])
    }
  let withInitializedTransactionVM = EVM.Transaction.initTx initialVM
  let fetcher = Fetch.noRpcConcreteFetcher
  Effects.runApp $ EVM.Stepper.interpret fetcher withInitializedTransactionVM stepper

executeSingleCall :: SourceCode -> ContractName -> FunctionName -> Args -> IO ExecResult
executeSingleCall src name func args = setupAndRunCall src name func args EVM.Stepper.execFully

executeSingleCallVM :: SourceCode -> ContractName -> FunctionName -> Args -> IO (VM Concrete)
executeSingleCallVM src name func args = setupAndRunCall src name func args EVM.Stepper.runFully

runtimeContract :: [Op] -> Contract
runtimeContract = initialContract . RuntimeCode . ConcreteRuntimeCode . assembleBytes

runValueCall :: Effects.App m => Op -> W256 -> Word64 -> PrankState -> m (VM Concrete)
runValueCall op requested available prank = do
  vm <- liftIO $ stToIO $ makeVm (defaultVMOpts :: VMOpts Concrete)
    { contract = runtimeContract [op, OpStop]
    , otherContracts = [(LitAddr 0xbeef, runtimeContract [OpStop])]
    , gas = available, gaslimit = available }
  let args = [requested, 0xbeef, 1, 0, 0, 0, 0]
      caller = set (#state % #prank) prank $ set (#state % #stack) args vm
  EVM.Stepper.interpret Fetch.noRpcConcreteFetcher caller EVM.Stepper.runFully

tests :: TestTree
tests = testGroup "Concrete execution tests"
  [ testCase "return-updated-input-argument" $ expectValue (AbiUInt 8 3) =<< executeSingleCall simpleUncheckedArithmeticExample "C" "a" [AbiUInt 8 1]
  , testCase "silent-overflow-in-unchecked-arithmetic" $ expectValue (AbiUInt 8 245) =<< executeSingleCall simpleUncheckedArithmeticExample "C" "a" [AbiUInt 8 250]
  , testCase "revert-on-arithmetic-overflow" $ expectRevert =<< executeSingleCall simpleCheckedArithmeticExample "C" "a" [AbiUInt 8 250]
  , testCase "unaligned-mload-survives-overwrite" $ do
      let original = AbiBytes 32 (BS.pack [0..31])
          replacement = AbiBytes 32 (BS.pack [32..63])
      res <- executeSingleCall unalignedMemoryExample "C" "overwrite" [original, replacement]
      expectValue (AbiTuple (V.fromList [replacement, original])) res
  , testCase "byte-index-counts-from-the-most-significant-byte" $ do
      let input = word (BS.pack [1..32])
          bytesAt = map (`Concrete.byteAt` input)
      assertEqual "all four limbs" [1..32] (bytesAt [0..31])
      assertEqual "out-of-range indexes" (replicate 5 0)
        (bytesAt [32, bit 64, bit 128, bit 192, maxBound])
  , testGroup "SWAP"
      [ testCase ("SWAP" <> show depth) $ do
          vm :: VM Concrete <- stToIO $ vmForEthrunCreation (BS.singleton (0x8f + depth))
          let step gas operands = stToIO $ execStateT (EVM.exec1 Effects.defaultConfig)
                vm { state = vm.state { gas = gas, stack = operands } }
              stack = [0..16]
              target = into depth
              expected = [target] <> [1..target - 1] <> [0] <> [target + 1..16]
          swapped <- step vm.state.gas stack
          assertEqual "complete stack after swap" expected swapped.state.stack
          short <- step 0 (take (into depth) stack)
          case short.result of
            Just (VMFailure StackUnderrun) -> pure ()
            other -> assertFailure ("expected StackUnderrun with zero gas, got " <> show other)
      | depth <- [1..16]
      ]
  , test "value calls must afford the full fee before returning the stipend" $ do
      -- A cold value call costs 3,000 + 11,300 up front, even if the
      -- caller's empty balance prevents the callee from running.
      forM_ [OpCall, OpCallcode] $ \op -> forM_ [0, maxBound] $ \requested -> do
        short <- runValueCall op requested 14_299 noPrank
        case short.result of
          Just (VMFailure (OutOfGas _ _)) -> pure ()
          other -> liftIO $ assertFailure $ "expected out of gas, got " <> show other
        assertEqualM "burned on exceptional halt" 14_299 short.burned
        exact <- runValueCall op requested 14_300 noPrank
        assertEqualM "insufficient balance" [0] exact.state.stack
        assertEqualM "unused stipend" 2_300 exact.state.gas
        assertEqualM "net call cost" 12_000 exact.burned
  , test "value calls from a new prank address pay the cold access fee" $
      forM_ [OpCall, OpCallcode] $ \op -> do
        let prank = PrankState (Just (LitAddr 0xcafe)) True
        result <- runValueCall op 0 14_300 prank
        assertEqualM "insufficient balance" [0] result.state.stack
        assertEqualM "cold access plus value fee minus stipend" 12_000 result.burned
        assertEqualM "unused stipend" 2_300 result.state.gas
  , test "pranked creation checks the prank caller's balance" $
      forM_ [OpCreate, OpCreate2] $ \op -> do
        let prankAddr = LitAddr 0xcafe
            prank = PrankState (Just prankAddr) True
            args = if op == OpCreate then [1, 0, 0] else [1, 0, 0, 0]
            run executingBalance prankBalance prankNonce = do
              vm <- liftIO $ stToIO $ makeVm (defaultVMOpts :: VMOpts Concrete)
                { contract = (runtimeContract [op, OpStop]) { balance = Lit executingBalance }
                , otherContracts = [(prankAddr, (runtimeContract [])
                    { balance = Lit prankBalance, nonce = prankNonce })]
                , gas = 300_000, gaslimit = 300_000 }
              let caller = set (#state % #prank) prank $ set (#state % #stack) args vm
              EVM.Stepper.interpret Fetch.noRpcConcreteFetcher caller EVM.Stepper.runFully
        funded <- run 0 1 (Just 0)
        assertBoolM "funded prank caller creates contract" (case funded.state.stack of
          [addr] -> addr /= 0
          _ -> False)
        assertEqualM "prank caller pays value" (Just (Lit 0))
          ((.balance) <$> Map.lookup prankAddr funded.env.contracts)
        unfunded <- run 1 0 (Just 0)
        assertEqualM "unfunded prank caller cannot create" [0] unfunded.state.stack
        assertEqualM "executing contract keeps value" (Just (Lit 1))
          ((.balance) <$> Map.lookup (LitAddr 0xacab) unfunded.env.contracts)
        nonceOverflow <- run 0 1 (Just maxBound)
        assertEqualM "prank caller nonce overflow prevents creation" [0]
          nonceOverflow.state.stack
        freshVm <- liftIO $ stToIO $ makeVm (defaultVMOpts :: VMOpts Concrete)
          { contract = runtimeContract [op, OpStop]
          , gas = 300_000, gaslimit = 300_000 }
        let freshCaller = set (#state % #prank) prank $
              set (#state % #stack) (0 : drop 1 args) freshVm
        fresh <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher freshCaller EVM.Stepper.runFully
        assertBoolM "fresh prank caller can create without value" (case fresh.state.stack of
          [addr] -> addr /= 0
          _ -> False)
        assertEqualM "creation plus new account spill" 195_600 fresh.burned
        assertEqualM "fresh prank caller nonce increments" (Just (Just 1))
          ((.nonce) <$> Map.lookup prankAddr fresh.env.contracts)
  , test "expectRevert keeps the gas charge for an exceptional DELEGATECALL" $ do
      vm <- liftIO $ stToIO $ makeVm (defaultVMOpts :: VMOpts Concrete)
        { contract = runtimeContract [OpDelegatecall, OpStop]
        , otherContracts = [(LitAddr 0xbeef, runtimeContract [OpPush0, OpInvalid])]
        , gas = 6_400, gaslimit = 6_400 }
      let expected = ExpectedRevert Nothing 1 False (Just vm.state.callEnv.contract) Nothing
          caller = vm
            { state = vm.state { stack = [200, 0xbeef, 0, 0, 0, 0] }
            , cheats = vm.cheats { expectedRevert = Just expected } }
      child <- liftIO $ stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) caller
      assertEqualM "only the cold access is spent on entry" 3_000 child.burned
      assertEqualM "forwarded gas" 200 child.state.gas
      assertEqualM "saved caller gas" [3_200] (map (.state.gas) child.frames)
      result <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher child EVM.Stepper.runFully
      assertEqualM "matched the caller's execution address" [1] result.state.stack
      assertEqualM "no gas returned" 3_200 result.state.gas
      assertEqualM "call cost plus the entire allowance" 3_200 result.burned
  , test "expectRevert returns child spill only for REVERT, not an exceptional halt" $
      forM_ [([OpPush0, OpPush0, OpRevert], 12_109), ([OpInvalid], 120_000)] $ \(halt, spent) -> do
        let code = [OpPush (Lit 1), OpPush0, OpSstore] <> halt
        vm <- liftIO $ stToIO $ makeVm (defaultVMOpts :: VMOpts Concrete)
          { contract = runtimeContract [OpDelegatecall, OpStop]
          , otherContracts = [(LitAddr 0xbeef, runtimeContract code)]
          , gas = 130_000, gaslimit = 130_000 }
        let expected = ExpectedRevert Nothing 1 False (Just vm.state.callEnv.contract) Nothing
            caller = vm
              { state = vm.state { stack = [120_000, 0xbeef, 0, 0, 0, 0] }
              , cheats = vm.cheats { expectedRevert = Just expected } }
        result <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher caller EVM.Stepper.runFully
        assertEqualM "matched revert" [1] result.state.stack
        assertEqualM "caller gas" (127_000 - spent) result.state.gas
        assertEqualM "cold access plus child charge" (3_000 + spent) result.burned
  , testCase "cheatcode returns unused gas to its caller" $ do
      let runWarp allowance = do
            vm <- executeSingleCallVM cheatGasExample "C" "warp" [AbiUInt 256 allowance]
            case vm.result of
              Just (VMSuccess (ConcreteBuf "")) -> pure ()
              other -> assertFailure $ "warp failed: " <> show other
            assertEqual "cheatcode ran" (Lit 123) vm.block.timestamp
            assertEqual "gas charged once" (maxBound - vm.state.gas) vm.burned
            pure vm.burned
      cost <- runWarp 0
      forM_ [10_000, maxBound] $ \allowance -> do
        actual <- runWarp allowance
        assertEqual "cost is independent of unused allowance" cost actual
  , test "failed cheatcode consumes exactly its capped allowance" $ do
      let available = 6_401
      forM_ [(0, 0), (200, 200), (maxBound, 6_301)] $ \(requested, consumed) -> do
        vm <- liftIO $ stToIO $ makeVm (defaultVMOpts :: VMOpts Concrete)
          { contract = runtimeContract [OpStaticcall, OpStop]
          , gas = available, gaslimit = available }
        -- Start at STATICCALL with an unknown four-byte selector in empty memory.
        let args = [requested, forceLit (forceEAddrToEWord EVM.cheatCode), 0, 4, 0, 0]
            caller = set (#state % #stack) args vm
        result <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher caller EVM.Stepper.runFully
        assertEqualM "failed subcall" [0] result.state.stack
        assertEqualM "gas retained by caller" (available - consumed) result.state.gas
        assertEqualM "gas burned" consumed result.burned
  , testCase "cheat-assume-satisfied" $ expectValue (AbiUInt 8 42) =<< executeSingleCall assumeCheatCodeExample "C" "a" [AbiUInt 8 42]
  , testCase "cheat-assume-failing" $ expectError AssumeCheatFailed =<< executeSingleCall assumeCheatCodeExample "C" "a" [AbiUInt 8 5]
  , testCase "console-log-does-not-revert" $ do
      res <- executeSingleCall consoleLogExample "C" "a" [AbiUInt 256 42]
      _ <- expectSuccess res
      pure ()
  , testCase "console-log-produces-trace" $ do
      vm <- executeSingleCallVM consoleLogExample "C" "a" [AbiUInt 256 42]
      let traces = concatMap flatten (traceForest vm)
          hasConsoleLog = any (\t -> case t.tracedata of ConsoleLog _ -> True; _ -> False) traces
      assertBool "Expected a ConsoleLog trace" hasConsoleLog
  , testCase "console-log-extcodesize-nonzero" $ do
      res <- executeSingleCall consoleLogExtcodesizeExample "C" "a" []
      val <- expectSuccess res
      let obtained = decodeAbiValue (AbiUIntType 256) (BS.fromStrict val)
      assertEqual "extcodesize of console addr should be nonzero" (AbiUInt 256 1) obtained
  , testCase "console-log-returns-correct-value" $ do
      res <- executeSingleCall consoleLogExample "C" "a" [AbiUInt 256 99]
      val <- expectSuccess res
      let obtained = decodeAbiValue (AbiUIntType 256) (BS.fromStrict val)
      assertEqual "return value should be x+1" (AbiUInt 256 100) obtained
  , testCase "console-log-multiple-calls" $ do
      vm <- executeSingleCallVM consoleLogMultipleExample "C" "a" [AbiUInt 256 5]
      let traces = concatMap flatten (traceForest vm)
          consoleLogs = filter (\t -> case t.tracedata of ConsoleLog _ -> True; _ -> False) traces
      assertEqual "Should have 2 console.log traces" 2 (length consoleLogs)
  , testGroup "Console log formatting"
    [ testCase "format-string" $ do
        let encoded = ConcreteBuf $ abiMethod "log(string)" (AbiTuple $ V.fromList [AbiString "hello world"])
        assertEqual "console.log(string) format" "console::log(\"hello world\")" (formatConsoleLog encoded)
    , testCase "format-uint" $ do
        let encoded = ConcreteBuf $ abiMethod "log(uint256)" (AbiTuple $ V.fromList [AbiUInt 256 42])
        assertEqual "console.log(uint256) format" "console::log(42)" (formatConsoleLog encoded)
    , testCase "format-string-uint" $ do
        let encoded = ConcreteBuf $ abiMethod "log(string,uint256)" (AbiTuple $ V.fromList [AbiString "count", AbiUInt 256 7])
        assertEqual "console.log(string,uint256) format" "console::log(\"count\", 7)" (formatConsoleLog encoded)
    , testCase "format-bool" $ do
        let encoded = ConcreteBuf $ abiMethod "log(bool)" (AbiTuple $ V.fromList [AbiBool True])
        assertEqual "console.log(bool) format" "console::log(true)" (formatConsoleLog encoded)
    , testCase "format-address" $ do
        let encoded = ConcreteBuf $ abiMethod "log(address)" (AbiTuple $ V.fromList [AbiAddress 0xdeadbeef])
        assertEqual "console.log(address) format" "console::log(0x00000000000000000000000000000000DeaDBeef)" (formatConsoleLog encoded)
    , testCase "format-no-args" $ do
        let encoded = ConcreteBuf $ abiMethod "log()" (AbiTuple $ V.fromList [])
        assertEqual "console.log() format" "console::log()" (formatConsoleLog encoded)
    , testCase "format-unknown-selector" $ do
        let encoded = ConcreteBuf $ BS.pack [0xde, 0xad, 0xbe, 0xef, 0x01, 0x02]
        let result = formatConsoleLog encoded
        assertBool "unknown selector should produce hex fallback" (T.isPrefixOf "console::log(0x" result)
    , testCase "format-short-input" $ do
        let encoded = ConcreteBuf $ BS.pack [0x01, 0x02]
        assertEqual "short input format" "console::log()" (formatConsoleLog encoded)
    ]
  , delegationTests
  , testGroup "Storage fetch cache"
    [ test "accessStorage-uses-fetched-storage" $ do
        let dummyContract =
              (initialContract (RuntimeCode (ConcreteRuntimeCode mempty)))
                { external = True }
        vm :: VM Concrete <- liftIO $ stToIO $ vmForEthrunCreation ""
        -- perform the initial access
        let ?conf = testEnv.config
        vm1 <- liftIO $ stToIO $ execStateT (EVM.accessStorage (LitAddr 0) (Lit 0) (pure . pure ())) vm
        -- it should fetch the contract first
        vm2 <- case vm1.result of
                Just (HandleEffect (Query (PleaseFetchContract _addr _ continue))) ->
                  liftIO $ stToIO $ execStateT (continue dummyContract) vm1
                _ -> internalError "unexpected result"
        -- then it should fetch the slot
        vm3 <- case vm2.result of
                Just (HandleEffect (Query (PleaseFetchSlot _addr _slot continue))) ->
                  liftIO $ stToIO $ execStateT (continue 1337) vm2
                _ -> internalError "unexpected result"
        -- perform the same access as for vm1
        vm4 <- liftIO $ stToIO $ execStateT (EVM.accessStorage (LitAddr 0) (Lit 0) (pure . pure ())) vm3

        -- there won't be query now as accessStorage uses fetch cache
        assertBoolM (show vm4.result) (isNothing vm4.result)
    ]
  , testGroup "Precompiled contracts"
      [ testGroup "Example (reverse)"
          [ test "reverses-input" $
              assertEqualM "example contract reverses"
                (execute 0xdeadbeef "foobar" 6) (Just "raboof")
          , test "rejects-length-mismatch" $
              assertEqualM "example contract fails on length mismatch"
                (execute 0xdeadbeef "foobar" 5) Nothing
          ]

      , testGroup "ECRECOVER"
          [ test "recovers-signer" $ do
              let
                r = hex "c84e55cee2032ea541a32bf6749e10c8b9344c92061724c4e751600f886f4732"
                s = hex "1542b6457e91098682138856165381453b3d0acae2470286fd8c8a09914b1b5d"
                v = hex "000000000000000000000000000000000000000000000000000000000000001c"
                h = hex "513954cf30af6638cb8f626bd3f8c39183c26784ce826084d9d267868a18fb31"
                a = hex "0000000000000000000000002d5e56d45c63150d937f2182538a0f18510cb11f"
              assertEqualM "successful recovery"
                (Just a)
                (execute 1 (h <> v <> r <> s) 32)
          , test "rejects-v-other-than-27-or-28" $ forM_ [0x1d, 0x1e] $ \v -> do
              let
                h = BS.replicate 31 0 <> BS.singleton 1
                vw = BS.replicate 31 0 <> BS.singleton v
                r = BS.replicate 31 0 <> BS.singleton 2
                s = BS.replicate 31 0 <> BS.singleton 1
              assertEqualM "v must be rejected" Nothing (execute 1 (h <> vw <> r <> s) 32)
          , test "rejects-made-up-values" $ do
              let
                r = hex "c84e55cee2032ea541a32bf6749e10c8b9344c92061724c4e751600f886f4731"
                s = hex "1542b6457e91098682138856165381453b3d0acae2470286fd8c8a09914b1b5d"
                v = hex "000000000000000000000000000000000000000000000000000000000000001c"
                h = hex "513954cf30af6638cb8f626bd3f8c39183c26784ce826084d9d267868a18fb31"
              assertEqualM "fail because bit flip"
                Nothing
                (execute 1 (h <> v <> r <> s) 32)
          ]
      , PrecompileTests.tests
      , p256Tests
      , testGroup "Precompile dispatch"
          [ test "concrete-empty-input-status" $ forM_ [0x0a, 0x10, 0x11, 0x100 :: Addr] $ \a -> do
              let code = BS.pack . mapMaybe maybeLitByteSimp $ V.toList $ assemble
                    [ OpPush (Lit 0)
                    , OpPush (Lit 0)
                    , OpPush (Lit 0)
                    , OpPush (Lit 0)
                    , OpPush (Lit (into a))
                    , OpGas
                    , OpStaticcall
                    , OpStop
                    ]
              vm <- liftIO $ stToIO $ vmForEthrunCreation code
              vm' <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher vm EVM.Stepper.runFully
              case vm'.result of
                Just (VMFailure (NonexistentPrecompile a')) | a == 0x10 || a == 0x11 -> assertEqualM "wrong address" a a'
                Just (VMSuccess _) | a == 0x0a || a == 0x100 -> assertEqualM "wrong status" [if a == 0x100 then 1 else 0] vm'.state.stack
                r -> liftIO $ assertFailure $ "unexpected result for " <> show a <> ": " <> show r
          , test "symbolic-call-with-empty-input-succeeds" $ do
              Just c <- solcRuntime "C" [i|
                  contract C {
                    function fun() public {
                      (bool success, ) = address(0x100).staticcall("");
                      assert(success);
                    }
                  } |]
              (e, []) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c (Just $ Sig "fun()" []) [] defaultVeriOpts
              assertBoolM "unexpected partial precompile" $ not (any isPartial e)
          ]
      ]
  ]

delegationTests :: TestTree
delegationTests = testGroup "EIP-7702 delegated calls"
  [ testCase "only exact runtime designations delegate" $ do
      delegationTarget (runtime indicator) @?= Just implementation
      let literalBytes = V.fromList (map LitByte (BS.unpack indicator))
      delegationTarget (initialContract (RuntimeCode (SymbolicRuntimeCode literalBytes))) @?= Just implementation
      forM_ [BS.take 22 indicator, indicator <> "\0", "\xef\x01\x01" <> word160Bytes implementation] $ \bs ->
        delegationTarget (runtime bs) @?= Nothing
      delegationTarget (initialContract (InitCode indicator mempty)) @?= Nothing
  , testGroup "storage, address, caller and value"
      [ testCase name $ do
          -- Store ADDRESS, CALLER and CALLVALUE in slots 0, 1 and 2.
          vm <- message op args (accounts (hex "305f553360015534600255")) 100000
          result <- finish vm
          result.state.stack @?= [1]
          let account a = result.env.contracts Map.! a
          (account context).storage @?= ConcreteStore (Map.fromList [(0, contextWord), (1, caller), (2, value)])
          (account (LitAddr implementation)).storage @?= ConcreteStore mempty
          (account authority).balance @?= Lit received
          (account self).balance @?= Lit (10 - received)
      | (name, op, args, context, contextWord, caller, value, received) <-
          [ ("CALL",         0xf1, [3], authority, 0xd0, 0xaa, 3, 3)
          , ("CALLCODE",     0xf2, [3], self,      0xaa, 0xaa, 3, 0)
          , ("DELEGATECALL", 0xf4, [],  self,      0xaa, 0xbb, 7, 0)
          ]
      ]
  , testCase "STATICCALL uses target jumps and CODE*, authority EXTCODE*" $ do
      -- JUMPDEST at 4 is inside PUSH data in the designation. Return
      -- CODESIZE, EXTCODESIZE, EXTCODEHASH and both code prefixes.
      let code = hex "600456005b385f52303b602052303f60405260015f60603960175f6080303c60a05ff3"
      result <- finish =<< message 0xfa [] (accounts code) 100000
      result.state.stack @?= [1]
      result.state.returndata @?= ConcreteBuf (word256Bytes (fromIntegral (BS.length code))
        <> word256Bytes 23 <> word256Bytes (keccak' indicator)
        <> padRight 32 (BS.take 1 code) <> padRight 32 indicator)
  , testCase "STATICCALL cannot write through a designation" $ do
      result <- finish =<< message 0xfa [] (accounts (hex "60015f55")) 100000
      result.state.stack @?= [0]
      (result.env.contracts Map.! authority).storage @?= ConcreteStore mempty
  , testCase "uncached DELEGATECALL charges both accesses before the 63/64 cap" $ do
      vm <- message 0xf4 [] [] 12400
      request <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
      next <- supply request 0xd0 (runtime indicator)
      child <- supply next implementation (runtime (hex "00"))
      child.state.callEnv.codeContract @?= LitAddr implementation
      child.state.gas @?= 6300
      result <- finish child
      result.state.gas @?= 6400
      result.state.stack @?= [1]
  , testCase "insufficient gas halts the caller before fetching delegated code" $ do
      forM_ [2999,5999] $ \gas -> do
        vm <- message 0xf1 [0] [(authority, runtime indicator)] gas
        result <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
        case result.result of
          Just (VMFailure (OutOfGas _ _)) -> pure ()
          other -> assertFailure ("expected OOG, got " <> show other)
        -- A failed delegation access records just the authority. A
        -- failure at the first gate does not even read the authority.
        length result.tx.accountReads @?= if gas < 3000 then 0 else 1
        (authority `elem` result.tx.accountReads) @?= (gas >= 3000)
  , testCase "missing sender does not restart checks at the warm price" $ do
      vm <- message 0xf1 [1] (accounts mempty) 20000
      result <- finish vm { state = vm.state { prank = noPrank { overrideCaller = Just (LitAddr 0xff) } } }
      result.state.stack @?= [0]
      result.state.gas @?= 20000 - 6000 - 11300 + 2300
  , testCase "revert rolls back value and writes but retains both warm accesses" $ do
      result <- finish =<< message 0xf1 [3] (accounts (hex "60015f555f5ffd")) 100000
      result.state.stack @?= [0]
      let signer = result.env.contracts Map.! authority
      signer.storage @?= ConcreteStore mempty
      signer.balance @?= Lit 0
      assertBool "reverted SSTORE lost its read" $ (authority, 0) `elem` result.tx.slotReads
      forM_ [authority, LitAddr implementation] $ \addr ->
        assertBool "call access was rolled back" (addr `elem` result.tx.subState.accessedAddresses)
  , testCase "a second designation is invalid code, not another hop" $ do
      result <- finish =<< message 0xf2 [0] (accounts (designation 0x1234)) 100000
      result.state.stack @?= [0]
      assertBool "second target must stay cold" (LitAddr 0x1234 `notElem` result.tx.subState.accessedAddresses)
  , testCase "delegation to a warm precompile executes empty code" $ do
      forM_ [2, 0x100] $ \precompile -> do
        result <- finish =<< message 0xfa [] [(authority, runtime (designation precompile))] 3100
        result.state.stack @?= [1]
        result.state.returndata @?= mempty
        result.state.gas @?= 0
  ]
  where
    runtime = initialContract . RuntimeCode . ConcreteRuntimeCode
    designation addr = hex "ef0100" <> word160Bytes addr
    self = LitAddr 0xaa
    authority = LitAddr 0xd0
    implementation = 0x60000000000000000000000000000000000000c0
    indicator = designation implementation
    accounts code = [(authority, runtime indicator), (LitAddr implementation, runtime code)]
    message :: Word8 -> [W256] -> [(Expr EAddr, Contract)] -> Word64 -> IO (VM Concrete)
    message op args others gas = do
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
        { contract = (runtime (BS.singleton op)) { balance = Lit 10 }
        , address = self, caller = LitAddr 0xbb, value = Lit 7, gas, stateGas = 3 * 97920
        , gaslimit = gas + 3 * 97920, otherContracts = others }
      pure (vm { state = vm.state { stack = [100000, 0xd0] <> args <> [0,0,0,0] } } :: VM Concrete)
    supply :: VM Concrete -> Addr -> Contract -> IO (VM Concrete)
    supply vm expected account = case vm.result of
      Just (HandleEffect (Query (PleaseFetchContract addr _ k))) -> do
        addr @?= expected
        stToIO $ execStateT (k account) vm
      other -> assertFailure ("expected account fetch, got " <> show other)
    finish vm = do
      result <- Effects.runApp $ EVM.Stepper.interpret Fetch.noRpcConcreteFetcher vm EVM.Stepper.runFully
      case result.result of
        Just (VMSuccess _) -> pure result
        other -> assertFailure ("expected caller success, got " <> show other)

p256Tests :: TestTree
p256Tests = testGroup "P256VERIFY"
  [ testCase "direct-call-charges-6900-even-for-invalid-input" $
      forM_ [(valid, one), (BS.init valid, mempty), (valid <> "\x00", mempty), (invalid, mempty)] $ \(input, expected) -> do
        vm :: VM Concrete <- stToIO $ makeVm (defaultVMOpts @Concrete)
          { address = LitAddr 0x100, calldata = (ConcreteBuf input, []), gas = 6901 }
        result <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
        assertEqual "remaining gas" 1 result.state.gas
        case result.result of
          Just (VMSuccess out) -> assertEqual "return data" expected out
          other -> assertFailure $ show other
  , test "staticcall-copies-only-returned-bytes" $
      forM_ [ (valid,   6900, 64, 1, one,    1)
            , (valid,   6900, 31, 1, one,    0xaa)
            , (valid,   6899, 64, 0, mempty, 0xaa)
            , (invalid, 6900, 64, 1, mempty, 0xaa)
            ] $ \(input, gas, size, status, expected, first) -> do
        let push = OpPush . Lit
            code = assembleBytes
              [ OpCalldatasize, push 0, push 0, OpCalldatacopy
              , push 0xaa, push 160, OpMstore, push 0xbb, push 192, OpMstore
              , push size, push 160, OpCalldatasize, push 0, push 0x100, push gas, OpStaticcall
              , push 160, OpMload, push 192, OpMload, OpStop ]
        vm :: VM Concrete <- liftIO $ stToIO $ makeVm defaultVMOpts
          { contract = initialContract (RuntimeCode (ConcreteRuntimeCode code)), calldata = (ConcreteBuf input, []) }
        result <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher
          vm { state = vm.state { returndata = ConcreteBuf "stale" } } EVM.Stepper.runFully
        assertEqualM "sentinels and call status" [0xbb, first, status] result.state.stack
        assertEqualM "full return data" expected result.state.returndata
  , testCase "symbolic-execution-resolves-known-results" $
      forM_ [(ConcreteBuf valid, one), (WriteWord (Lit 0) (Var "hash") mempty, mempty)] $ \(input, expected) ->
        runSymbolic input >>= \case
          Just (VMSuccess out) -> assertEqual "return data" expected out
          other -> assertFailure $ show other
  , testCase "symbolic-input-stops-with-a-partial" $
      forM_ [AbstractBuf "data", WriteWord (Lit 0) (Var "hash") (ConcreteBuf valid)] $ \input ->
        runSymbolic input >>= \case
          Just (Unfinished UnexpectedSymbolicArg{opcode = "P256VERIFY"}) -> pure ()
          other -> assertFailure $ show other
  ]
  where
    runSymbolic input = stToIO $ do
      vm :: VM Symbolic <- makeVm defaultVMOpts { address = LitAddr 0x100, calldata = (input, []) }
      result <- execStateT (EVM.exec1 Effects.defaultConfig) vm
      pure result.result
    -- Wycheproof ecdsa_secp256r1_sha256_p1363 #200: high s, trailing
    -- zero bytes in y. Padding or truncating the length cases would pass.
    valid = BS.concat $ map hex
      [ "2f77668a9dfbf8d5848b9eeb4a7145ca94c6ed9236e4a773f6dcafa5132b2f91"
      , "4cd0429bbabd2827009d6fcd843d4ce39c3e42e2d1631fd001985a79d1fd8b43"
      , "9638bf12dd682f60be7ef1d0e0d98f08b7bca77a1a2b869ae466189d2acdabe3"
      , "3cf03d614d8939cfd499a07873fac281618f06b8ff87e8015c3f497265004935"
      , "84fa174d791c72bf2ce3880a8960dd2a7c7a1338a82f85a9e59cdbde80000000" ]
    invalid = BS.cons 0 (BS.tail valid)
    one = ConcreteBuf (word256Bytes 1)

expectValue :: AbiValue -> ExecResult -> IO ()
expectValue expectedVal res = do
  let abiType = abiValueType expectedVal
  bs <- expectSuccess res
  let obtainedVal = decodeAbiValue abiType (BS.fromStrict bs)
  assertEqual "Incorrect result of concrete execution" expectedVal obtainedVal

expectSuccess :: ExecResult -> IO ByteString
expectSuccess res = do
  buf <- assertRight res
  case buf of
    ConcreteBuf bs -> pure bs
    _ -> assertFailure $ "Unexpected symbolic buffer: " <> show buf

expectRevert :: ExecResult -> IO ()
expectRevert res = do
  err <- assertLeft res
  case err of
    Revert _ -> pure ()
    _ -> assertFailure "Revert was expected, but got a different EVM error"

expectError :: EvmError -> ExecResult -> IO ()
expectError expectedErr res = do
  err <- assertLeft res
  assertEqual "Incorrect error obtained from concrete execution" expectedErr err

assertLeft :: Either e a -> IO e
assertLeft = \case
  Left e -> pure e
  Right _ -> assertFailure "Left we expected, but got Right"

assertRight :: Show e => Either e a -> IO a
assertRight = \case
  Left e -> assertFailure $ "Unexpected error: " <> show e
  Right x -> pure x

simpleUncheckedArithmeticExample :: Text
simpleUncheckedArithmeticExample = [here|
  contract C {
    function a(uint8 x) public returns (uint8 b) {
      unchecked { b = x*2+1; }
    }
  }
|]

simpleCheckedArithmeticExample :: Text
simpleCheckedArithmeticExample = [here|
  contract C {
    function a(uint8 x) public returns (uint8 b) {
      b = x*2+1;
    }
  }
|]

unalignedMemoryExample :: Text
unalignedMemoryExample = [here|
  contract C {
    function overwrite(bytes32 original, bytes32 replacement) public pure returns (bytes32, bytes32) {
      assembly {
        mstore(1, original)
        let saved := mload(1)
        mstore(1, replacement)
        mstore(33, saved)
        return(1, 64)
      }
    }
  }
|]

cheatGasExample :: SourceCode
cheatGasExample = [here|
  contract C {
    function warp(uint256 allowance) external {
      address cheats = 0x7109709ECfa91a80626fF3989D68f67F5b1DD12D;
      (bool ok,) = cheats.call{gas: allowance}(abi.encodeWithSignature("warp(uint256)", uint256(123)));
      require(ok);
    }
  }
|]

assumeCheatCodeExample :: Text
assumeCheatCodeExample = [here|
  interface Hevm {function assume(bool) external;}
  contract C {
    function a(uint8 x) public returns (uint8 b) {
      Hevm hevm = Hevm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
      hevm.assume(x > 10);
      b = x;
    }
  }
|]

consoleLogExtcodesizeExample :: Text
consoleLogExtcodesizeExample = [here|
  contract C {
    function a() public view returns (uint256) {
      address console = 0x000000000000000000636F6e736F6c652e6c6f67;
      uint256 sz;
      assembly { sz := extcodesize(console) }
      return sz;
    }
  }
|]

consoleLogMultipleExample :: Text
consoleLogMultipleExample = [here|
  contract C {
    function a(uint256 x) public view returns (uint256) {
      address console = 0x000000000000000000636F6e736F6c652e6c6f67;
      bytes memory p1 = abi.encodeWithSignature("log(string)", "before");
      (bool s1,) = console.staticcall(p1);
      require(s1);
      bytes memory p2 = abi.encodeWithSignature("log(uint256)", x);
      (bool s2,) = console.staticcall(p2);
      require(s2);
      return x;
    }
  }
|]

consoleLogExample :: Text
consoleLogExample = [here|
  contract C {
    function a(uint256 x) public view returns (uint256) {
      address console = 0x000000000000000000636F6e736F6c652e6c6f67;
      bytes memory payload = abi.encodeWithSignature("log(string,uint256)", "value is", x);
      (bool s,) = console.staticcall(payload);
      require(s);
      return x + 1;
    }
  }
|]

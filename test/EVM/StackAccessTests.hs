module EVM.StackAccessTests (tests) where

import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT)
import Data.Bits (xor)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Text qualified as T
import Data.Typeable (Typeable)
import Data.Vector qualified as V
import Data.Vector.Storable qualified as VS
import Data.Word (Word8, Word64)
import Optics.Core ((%), set)
import Test.Tasty
import Test.Tasty.HUnit

import EVM (defaultVMOpts, exec1, initialContract, isValidJumpDest, makeVm, mkOpIxMap, opSize)
import EVM.Assembler (assemble, assembleBytes)
import EVM.Dapp (emptyDapp)
import EVM.Debugger (View(..), CodeLine(..), mkView, newSession)
import EVM.Effects (defaultConfig)
import EVM.Exec (run)
import EVM.Op (getOp, getOpWithImmediate, intToOpName, opString)
import EVM.Test.Asm (AsmOp(..), asm)
import EVM.Test.Helpers (hex)
import EVM.Types

runtime :: [Word8] -> ContractCode
runtime = RuntimeCode . ConcreteRuntimeCode . BS.pack

symbolic :: [Expr Byte] -> ContractCode
symbolic = RuntimeCode . SymbolicRuntimeCode . V.fromList

execute :: forall t. (VMOps t, Typeable t) => ContractCode -> Gas t -> [Operand t] -> IO (VM t)
execute code gas stack = stToIO $ do
  vm <- makeVm (defaultVMOpts @t) { contract = initialContract code, gas }
  execStateT (run defaultConfig) (set (#state % #stack) stack vm)

success :: VM t -> Assertion
success vm = case vm.result of
  Just (VMSuccess _) -> pure ()
  other -> assertFailure ("expected success, got " <> show other)

failure :: EvmError -> VM t -> Assertion
failure err vm = case vm.result of
  Just (VMFailure e) -> e @?= err
  other -> assertFailure ("expected " <> show err <> ", got " <> show other)

-- Enumerate the EIP's operand domain and inverse encoding, independently
-- of the decoder. Stack words are their zero-based indices from the top.
singles :: [(Word8, Word8)]
singles = zip ([128..255] <> [0..90]) [17..235]

pairs :: [(Word8, (Word8, Word8))]
pairs =
  [ (16 * (high `xor` 8) + (15 - low), (n, m))
  | n <- [1..14], m <- [n+1..30-n]
  , let (high, low) = if m <= 16 then (n - 1, m - 1) else (29 - m, n - 1)
  ]

swapped :: W256 -> W256 -> [W256] -> [W256]
swapped n m = map (\i -> if i == n then m else if i == m then n else i)

-- A successful step uses the exact stack depth and gas. Also run one
-- word short, checking for a real exceptional halt rather than a STOP.
checkAccess :: [Word8] -> Word64 -> [W256] -> [W256] -> Assertion
checkAccess bytes gas stack expected = do
  vm <- execute (runtime bytes) gas stack
  success vm
  vm.state.pc @?= 2
  vm.state.gas @?= gas - 3
  assertEqual (show bytes) expected vm.state.stack
  failure StackUnderrun =<< execute (runtime bytes) gas (init stack)

checkEncoding :: Word8 -> Word8 -> Op -> Assertion
checkEncoding op x decoded = do
  let bytes = [op, x]
  fmap (Lit . fromIntegral) (getOpWithImmediate op x) @?= decoded
  assembleBytes [decoded] @?= BS.pack bytes
  assemble [decoded] @?= V.fromList (map LitByte bytes)
  VS.toList (mkOpIxMap (runtime (bytes <> [0]))) @?= [0, 0, 1]

instructions :: [(Word8, Word8, String)]
instructions = [(0xe6, 91, "DUPN"), (0xe7, 91, "SWAPN"), (0xe8, 82, "EXCHANGE")]

tests :: TestTree
tests = testGroup "EIP-8024"
  [ testCase "all DUPN and SWAPN encodings, exact depth and underflow" $
      forM_ singles $ \(x, n) -> do
        checkEncoding 0xe6 x (OpDupN n)
        checkEncoding 0xe7 x (OpSwapN n)
        let depth = fromIntegral n
        checkAccess [0xe6, x] 3 [0..depth-1] (depth-1 : [0..depth-1])
        checkAccess [0xe7, x] 3 [0..depth] (swapped 0 depth [0..depth])
  , testCase "all EXCHANGE pairs, exact depth and underflow" $ do
      sort (map fst pairs) @?= [0..81] <> [128..255]
      forM_ pairs $ \(x, (n, m)) -> do
        checkEncoding 0xe8 x (OpExchange n m)
        let stack = [0..fromIntegral m]
        checkAccess [0xe8, x] 3 stack (swapped (fromIntegral n) (fromIntegral m) stack)
  , testCase "invalid assembly operands including Word8 wraparound" $
      forM_ ([f n | f <- [OpDupN, OpSwapN], n <- [0, 16, 236, 255]] <>
        [OpExchange 0 1, OpExchange 1 1, OpExchange 2 1, OpExchange 15 16, OpExchange 2 255]) $ \op -> do
          result <- try @ErrorCall (evaluate (BS.length (assembleBytes [op])))
          case result of
            Left _ -> pure ()
            Right _ -> assertFailure ("assembled " <> show op)
  , testCase "all forbidden bytes halt even with enough stack and gas" $
      forM_ instructions $ \(op, first, _) -> forM_ [first..127] $ \x -> do
        getOpWithImmediate op x @?= OpInvalid
        let code = runtime [op, x]
        VS.toList (mkOpIxMap code) @?= [0, 1]
        vm <- execute @Concrete code 7 [0..235]
        failure (UnrecognizedOpcode op) vm
        vm.state.gas @?= 0
        vm.state.pc @?= 0
        failure (UnrecognizedOpcode op) =<< execute @Symbolic code () []
  , testCase "charge gas first, including on invalid or empty stack" $
      forM_ instructions $ \(op, first, _) -> do
        forM_ [0..2] $ \gas -> forM_ [0, first] $ \x ->
          failure (OutOfGas gas 3) =<< execute @Concrete (runtime [op, x]) gas []
        failure StackUnderrun =<< execute @Concrete (runtime [op, 0]) 3 []
  , testCase "STATICCALL at the exact gas boundary and one gas short" $
      forM_ [(OpDupN 17, 17), (OpSwapN 17, 18), (OpExchange 1 2, 3)] $ \(op, depth) -> do
        let cost = fromIntegral (depth * 2 + 3)
            callee = BS.replicate depth 0x5f <> assembleBytes [op]
            contract = initialContract . RuntimeCode . ConcreteRuntimeCode
        forM_ [(cost, 1), (cost-1, 0)] $ \(gas, expected) -> do
          vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
            { contract = contract (hex "5f5f5f5f61adad60" <> BS.pack [gas, 0xfa])
            , otherContracts = [(LitAddr 0xadad, contract callee)] }
          end <- stToIO $ execStateT (run defaultConfig) vm
          success end
          end.state.stack @?= [expected]
  , testCase "end of code supplies a zero immediate and still checks depth" $ do
      checkAccess [0xe6] 4 [0..144] (144 : [0..144])
      checkAccess [0xe7] 4 [0..145] (swapped 0 145 [0..145])
      checkAccess [0xe8] 4 [0..16] (swapped 9 16 [0..16])
      getOp 0xe6 @?= OpDupN 145
      getOp 0xe7 @?= OpSwapN 145
      getOp 0xe8 @?= OpExchange 9 16
  , testCase "full stack permits only the in-place operations" $ do
      let full = [0..1023]
      vm <- execute @Concrete (runtime [0xe6, 90]) 3 (init full)
      success vm
      vm.state.stack @?= 234 : init full
      failure StackLimitExceeded =<< execute @Concrete (runtime [0xe6, 90]) 3 full
      forM_ [([0xe7, 90], 0, 235), ([0xe8, 0x8f], 1, 29)] $ \(bytes, n, m) -> do
        end <- execute @Concrete (runtime bytes) 3 full
        success end
        end.state.stack @?= swapped n m full
  , testCase "mixed instructions advance PC in runtime and initcode" $ do
      let code = hex "e680e781e88e58"
      forM_ [RuntimeCode (ConcreteRuntimeCode code), InitCode code mempty] $ \c -> do
        vm <- execute @Concrete c 11 [0..17]
        success vm
        vm.state.pc @?= 7
        vm.state.gas @?= 0
        vm.state.stack @?= [6,17,1,0] <> [2..16] <> [16]
  , testCase "symbolic stack values are permuted without concretization" $ do
      let stack = [Var (T.pack (show i)) | i <- [0..17 :: Int]]
          code = assemble [OpDupN 17, OpSwapN 18, OpExchange 1 2]
      vm <- execute @Symbolic (RuntimeCode (SymbolicRuntimeCode code)) () stack
      success vm
      vm.state.stack @?= map (stack !!) ([17,1,0] <> [2..16] <> [16])
      vm.state.pc @?= 6
  , testCase "symbolic immediates are partial, not padding or PUSH data" $
      forM_ instructions $ \(op, _, name) -> do
        let arg = AbstractBuf "arg"
            b = ReadByte (Lit 0) arg
            code = symbolic [LitByte op, b, LitByte 0x5b]
        VS.toList (mkOpIxMap code) @?= [0]
        forM_ [code, InitCode (BS.singleton op) arg] $ \c -> do
          vm <- execute @Symbolic c () []
          case vm.result of
            Just (Unfinished UnexpectedSymbolicArg{opcode}) -> opcode @?= name
            other -> assertFailure ("expected symbolic immediate, got " <> show other)
        vm <- execute @Symbolic (symbolic [b]) () []
        case vm.result of
          Just (Unfinished UnexpectedSymbolicArg{}) -> pure ()
          other -> assertFailure ("expected symbolic opcode, got " <> show other)
  , testCase "a known byte in the constructor suffix is not padding" $ do
      vm <- execute @Symbolic (InitCode (hex "e6") (ConcreteBuf (hex "80"))) () (map Lit [0..16])
      success vm
      vm.state.stack @?= map Lit (16 : [0..16])
  , controlFlow
  , tooling
  ]

controlFlow :: TestTree
controlFlow = testGroup "JUMPDEST analysis"
  [ testCase "JUMP and taken JUMPI allow only 5b at the immediate position" $
      forM_ instructions $ \(op, _, _) -> forM_ [0..255] $ \x ->
        forM_ [(0x56, [2]), (0x57, [2, 1])] $ \(jump, args) -> do
          vm <- execute @Concrete (runtime [jump, op, x, 0x58]) 20 args
          if x == 0x5b then success vm >> (vm.state.stack @?= [3])
                       else failure BadJumpDestination vm
  , testCase "PUSH masking is unchanged for every immediate, including cascades" $
      forM_ instructions $ \(op, _, _) -> forM_ [0..255] $ \x -> do
        let bytes = [op, x, 0x5b, 0x60, 0x5b, 0xe6, 0x5b] <> replicate 33 0x5b
            legacy _ [] = []
            legacy i (b:rest) = let n = if 0x60 <= b && b <= 0x7f then fromIntegral b - 0x5f else 0
                                in [i | b == 0x5b] <> legacy (i+1+n) (drop n rest)
        forM_ [runtime bytes, symbolic (map LitByte bytes)] $ \code -> do
          vm <- stToIO $ makeVm (defaultVMOpts @Symbolic) { contract = initialContract code }
          filter (isValidJumpDest vm) [0..length bytes] @?= legacy 0 bytes
  , testCase "symbolic JUMPI cannot merge a jump into a SWAPN immediate" $ do
      -- 0x19 is NOT when decoded alone. Speculating from it without
      -- validating the target would rejoin the fall-through at PC 3.
      let code = runtime [0x57, 0xe7, 0x19, 0x00]
          stack = Lit 2 : Var "cond" : map Lit [0..170]
      vm <- stToIO $ makeVm (defaultVMOpts @Symbolic) { contract = initialContract code }
      pending <- stToIO $ execStateT (exec1 defaultConfig) $
        set (#state % #stack) stack $ set (#state % #memory) (SymbolicMemory mempty) vm
      case pending.result of
        Just (HandleEffect (Query (PleaseAskSMT _ _ choose))) -> do
          failure BadJumpDestination =<< stToIO (execStateT (choose (Case True)) pending)
          success =<< stToIO (execStateT (choose (Case False) >> run defaultConfig) pending)
        other -> assertFailure ("expected a branch, got " <> show other)
  , testCase "symbolic runtime scans past metadata-like bytes" $ do
      let bytes = BS.unpack (hex "a165627a7a72305820e65b")
          code = symbolic (map LitByte bytes)
      mkOpIxMap code @?= mkOpIxMap (runtime bytes)
      vm <- stToIO $ makeVm (defaultVMOpts @Symbolic) { contract = initialContract code }
      assertBool "JUMPDEST after invalid DUPN" (isValidJumpDest vm 10)
  , testCase "symbolic immediates make later jump destinations undecidable" $ do
      let x = ReadByte (Lit 0) (AbstractBuf "x")
          code = symbolic [LitByte 0x56, LitByte 0xe6, x, LitByte 0x5b]
      forM_ [2, 3] $ \dest -> do
        vm <- execute @Symbolic code () [Lit dest]
        case vm.result of
          Just (Unfinished JumpIntoSymbolicCode{jumpDst}) -> jumpDst @?= fromIntegral dest
          other -> assertFailure ("expected partial jump, got " <> show other)
      let masked = symbolic [LitByte 0x56, LitByte 0xe6, LitByte 0x60, x, LitByte 0x5b]
      success =<< execute @Symbolic masked () [Lit 4]
      failure BadJumpDestination =<< execute @Symbolic masked () [Lit 3]
  ]

tooling :: TestTree
tooling = testGroup "tooling"
  [ testCase "names, operands and instruction widths" $ do
      forM_ instructions $ \(op, _, name) -> do
        intToOpName (fromIntegral op) @?= name
        opSize op @?= 2
      opString (0 :: Int, OpDupN 17) @?= "00 DUPN 17"
      opString (2 :: Int, OpSwapN 108) @?= "02 SWAPN 108"
      opString (4 :: Int, OpExchange 14 15) @?= "04 EXCHANGE 14 15"
      let bytes = asm [Target 0, I OpJump, I (OpDupN 17), I (OpSwapN 108), I (OpExchange 14 15), I OpJumpdest]
      vm <- execute @Concrete (RuntimeCode (ConcreteRuntimeCode bytes)) 12 []
      success vm
      vm.state.pc @?= 41
  , testCase "debugger shows decoded operands and one-byte INVALID (EIP vectors)" $
      forM_ [("e6805b", [(0,"DUPN",Just "17"), (2,"JUMPDEST",Nothing)])
            ,("e7db", [(0,"SWAPN",Just "108")])
            ,("e75b", [(0,"INVALID",Nothing), (1,"JUMPDEST",Nothing)])
            ,("e6605b", [(0,"INVALID",Nothing), (1,"PUSH1",Just "0x5b")])
            ,("e7610000", [(0,"INVALID",Nothing), (1,"PUSH2",Just "0x0000")])
            ,("e65f", [(0,"INVALID",Nothing), (1,"PUSH0",Nothing)])
            ,("e89de82fe850e851e8", [(0,"EXCHANGE",Just "2 3"), (2,"EXCHANGE",Just "1 19"),
                (4,"EXCHANGE",Just "14 16"), (6,"EXCHANGE",Just "14 15"), (8,"EXCHANGE",Just "9 16")])
            ,("e852", [(0,"INVALID",Nothing), (1,"MSTORE",Nothing)])] $ \(encoded, expected) -> do
        let code = RuntimeCode (ConcreteRuntimeCode (hex encoded))
        vm <- stToIO $ makeVm (defaultVMOpts @Concrete) { contract = initialContract code }
        view <- newSession emptyDapp vm >>= mkView
        [(line.pc, line.op, line.arg) | line <- view.code] @?= expected
        [view.op] @?= map (.op) (take 1 view.code)
  ]

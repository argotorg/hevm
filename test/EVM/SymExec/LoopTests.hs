{-# LANGUAGE QuasiQuotes #-}

module EVM.SymExec.LoopTests (tests) where

import Control.Monad
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict
import Data.ByteString qualified as BS
import Data.List qualified as List
import Data.Maybe
import Data.String.Here
import Data.Text qualified as T
import Data.Vector qualified as V
import Data.Word (Word8)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck qualified as QC
import Witch (into)

import Optics.Core hiding (pre, re, elements)
import Optics.State

import EVM (defaultVMOpts, exec1, initialContract, makeVm)
import EVM.ABI
import EVM.Exec (exec)
import EVM.Expr qualified as Expr
import EVM.Format (hexByteString)
import EVM.Merge qualified as Merge
import EVM.ShiftLoop qualified as ShiftLoop
import EVM.Solidity
import EVM.Solvers
import EVM.SymExec
import EVM.Traversals (mapExpr, mapProp)
import EVM.Types hiding (Env)
import EVM.Effects

import EVM.Test.Helpers

-- while (n != 0) { body; n >>= k; } starting at PC 4
shiftCode :: Word8 -> Word8 -> [Word8] -> BS.ByteString
shiftCode slot k body = BS.pack $
  [0x5f, 0x35, 0x60, 7, 0x5b, 0x5f, 0x80 + slot, 0x14, 0x61, 0, 23 + fromIntegral (length body), 0x57]
  <> body <> [0x60, k, 0x80 + slot, 0x90, 0x1c, 0x8f + slot, 0x50, 0x61, 0, 4, 0x56, 0x5b]

loopAt4 :: BS.ByteString -> Int -> Maybe ShiftLoop.ShiftLoop
loopAt4 code = ShiftLoop.shiftLoop code (\pc -> BS.indexMaybe code pc == Just 0x5b) 4

-- a = (a * x) >> bits; x = (x * x) >> bits;
scaledProducts :: Word8 -> [Word8]
scaledProducts bits = concat
  [ [0x60, bits, 0x82, factor, 0x02, 0x90, 0x1c, dest, 0x50]
  | (factor, dest) <- [(0x82, 0x90), (0x83, 0x91)] ]

-- If the low digit is nonzero, copy x into a. Then halve x.
digitLoop :: Word8 -> BS.ByteString
digitLoop k = shiftCode 3 k
  [0x5f, 0x60, 2 ^ k - 1, 0x84, 0x16, 0x14, 0x61, 0, 25, 0x57, 0x81, 0x90, 0x50, 0x5b,
   0x60, 1, 0x82, 0x90, 0x1c, 0x91, 0x50]

-- Infer bounds before substituting the concrete inputs used for execution.
checkBounds :: BS.ByteString -> [Expr EWord] -> W256 -> W256 -> QC.Property
checkBounds bytes args x n = QC.ioProperty $ stToIO $ do
  let inputs = args <> [Var "n"]
      bind :: Expr a -> Expr a
      bind (Var "n") = Lit n
      bind (Var "x") = Lit x
      bind e = e
      before = map (fromJust . Expr.maybeLitWordSimp . mapExpr bind) inputs
  vm <- makeVm @Concrete (defaultVMOpts @Concrete)
    { contract = initialContract (RuntimeCode (ConcreteRuntimeCode bytes)) }
  end <- execStateT (exec defaultConfig) $ vm & set (#state % #pc) 4 & set (#state % #stack) before
  pure $ case (end.result, loopAt4 bytes (length before)) of
    (Just VMSuccess{}, Just loop) ->
      let assumed = [PLEq (Lit (n `div` 2)) (Var "n")]
          facts = ShiftLoop.bounds loop assumed inputs (map Lit (take loop.written end.state.stack))
      in not (null facts) && all ((== PBool True) . Expr.simplifyProp . mapProp bind) facts
    _ -> False

tests :: [TestTree]
tests =
  [ testGroup "max-iterations"
    [ test "concrete-loops-reached" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun() external payable returns (uint) {
                uint count = 0;
                for (uint i = 0; i < 5; i++) count++;
                return count;
              }
            }
            |]
        let sig = Just $ Sig "fun()" []
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf {maxConcreteIter = Just 3 }}
        (e, []) <- withDefaultSolver $
          \s -> checkAssert s defaultPanicCodes c sig [] opts
        assertBoolM "The expression is not partial" $ any isPartial e
    -- concrete loops have their own bound, maxIter is for symbolic ones
    , test "concrete-loops-ignore-max-iterations" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun() external payable returns (uint) {
                uint count = 0;
                for (uint i = 0; i < 255; i++) count++;
                return count;
              }
            }
            |]
        let sig = Just $ Sig "fun()" []
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf {maxIter = Just 3, maxConcreteIter = Just 10000 }}
        (e, []) <- withDefaultSolver $
          \s -> checkAssert s defaultPanicCodes c sig [] opts
        assertBoolM "The expression is partial" $ not $ any isPartial e
    , test "concrete-loops-not-reached" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun() external payable returns (uint) {
                uint count = 0;
                for (uint i = 0; i < 5; i++) count++;
                return count;
              }
            }
            |]

        let sig = Just $ Sig "fun()" []
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf {maxConcreteIter = Just 6 }}
        (e, []) <- withDefaultSolver $
          \s -> checkAssert s defaultPanicCodes c sig [] opts
        assertBoolM "The expression is partial" $ not $ any isPartial e
    , test "symbolic-loops-reached" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun(uint j) external payable returns (uint) {
                uint count = 0;
                for (uint i = 0; i < j; i++) count++;
                return count;
              }
            }
            |]
        let veriOpts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf { maxIter = Just 5 }}
        (e, []) <- withDefaultSolver $
          \s -> checkAssert s defaultPanicCodes c (Just (Sig "fun(uint256)" [AbiUIntType 256])) [] veriOpts
        assertBoolM "The expression MUST be partial" $ any (Expr.containsNode isPartial) e
    , test "merged-branch-in-loop-reaches-bound" $ do
        -- the Yul `for {} and(y, 8) {} { if y { continue } }`: under its condition the loop's
        -- condition is concrete, so only the merged `if` can count the iterations
        let c = fromJust $ hexByteString "6104005f80376020515b60088116601257005b80601b575b6009565b601756"
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf { maxIter = Just 5 }}
        (e, _) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] opts
        assertBoolM "The expression MUST be partial" $ any (Expr.containsNode isPartial) e
    , test "jumptable-without-solver" $ do
        -- jumps to table[selector mod 3], read with CODECOPY as Vyper's dispatcher does;
        -- the empty solver answers nothing, so the targets must be found without it
        let c = fromJust $ hexByteString $ "5f3560e01c600260038206600" <> "11b61003301601e395f5156"
              <> "5b60015f5260205ff3" <> "5b60025f5260205ff3" <> "5b60035f5260205ff3" <> "00180021002a"
        (e, _) <- withSolvers EmptySolver 1 Nothing defMemLimit $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "The expression must not be partial" $ not (any (Expr.containsNode isPartial) e)
        assertEqualM "One path per table entry" 3 (length (filter Expr.isSuccess e))
    , test "inconsistent-paths" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun(uint j) external payable returns (uint) {
                require(j <= 1000);
                uint count = 0;
                for (uint i = 0; i < j; i++) count++;
                return count;
              }
            }
            |]
        let sig = Just $ Sig "fun(uint256)" [AbiUIntType 256]
            -- we don't ask the solver about the loop condition until we're
            -- already in an inconsistent path (i == 5, j <= 1000, i < j), so we
            -- will continue looping here until we hit max iterations
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf { maxIter = Just 10, askSmtIters = 5 }}
        (e, []) <- withDefaultSolver $
          \s -> checkAssert s defaultPanicCodes c sig [] opts
        assertBoolM "The expression MUST be partial" $ any (Expr.containsNode isPartial) e
    , test "bounded-loop-fully-explored" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun(uint j) external payable returns (uint) {
                require(j <= 3);
                uint count = 0;
                for (uint i = 0; i < j; i++) count++;
                return count;
              }
            }
            |]
        let sig = Just $ Sig "fun(uint256)" [AbiUIntType 256]
            -- the loop condition is decided by j's bound, by simplification or by forking on j's 4 values
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf { maxIter = Just 10, askSmtIters = 5 }}
        (e, []) <- withDefaultSolver $
          \s -> checkAssert s defaultPanicCodes c sig [] opts
        assertBoolM "The bounded loop must not be partial" $ not (any (Expr.containsNode isPartial) e)
        assertEqualM "All feasible iteration counts remain" (map Lit [0..3])
          (List.sort [Expr.readWord (Lit 0) buf | Success _ _ buf _ <- e])
    , test "mem-tuple" $ do
        Just c <- solcRuntime "C"
          [i|
            contract C {
              struct Pair {
                uint x;
                uint y;
              }
              function prove_tuple_pass(Pair memory p) public pure {
                uint256 f = p.x;
                uint256 g = p.y;
                unchecked {
                  p.x+=p.y;
                  assert(p.x == (f + g));
                }
              }
            }
          |]
        let opts = defaultVeriOpts
        let sig = Just $ Sig "prove_tuple_pass((uint256,uint256))" [AbiTupleType (V.fromList [AbiUIntType 256, AbiUIntType 256])]
        (_, []) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] opts
        pure ()
    , test "symbolic-loops-not-reached" $ do
        Just c <- solcRuntime "C"
            [i|
            contract C {
              function fun(uint j) external payable returns (uint) {
                require(j <= 3);
                uint count = 0;
                for (uint i = 0; i < j; i++) count++;
                return count;
              }
            }
            |]
        let sig = Just $ Sig "fun(uint256)" [AbiUIntType 256]
            -- askSmtIters is low enough here to avoid the inconsistent path
            -- conditions, so we never hit maxIters
            opts = (defaultVeriOpts :: VeriOpts) { iterConf = defaultIterConf {maxIter = Just 5, askSmtIters = 1 }}
        (e, []) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] opts
        assertBoolM "The expression MUST NOT be partial" $ not (any (Expr.containsNode isPartial) e)
    ]
  , testGroup "abstract-shift-loops"
    [ testCase "keep the normal exit and the empty revert" $ do
        -- require(n & 1 != 0); x = 9;
        let code = shiftCode 2 1 [0x81, 0x60, 1, 0x16, 0x61, 0, 23, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x60, 9, 0x90, 0x50]
                <> BS.pack [0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]
            env = Env testEnv.config { abstractShiftLoops = True }
        paths <- runEnv env $ withDefaultSolver $ \s -> getExprEmptyStore s code Nothing [] defaultVeriOpts
        assertEqual "two complete paths" 2 (length paths)
        assertEqual "empty revert" [mempty] [buf | Failure _ _ (Revert buf) <- paths]
        assertBool "zero trips keep x, otherwise x is unconstrained" $ case
            [Expr.readWord (Lit 0) buf | Success _ _ buf _ <- paths] of
          [ITE _ (Var _) (Lit 7)] -> True
          _ -> False
    , testCase "only summarize balanced stack operations with a decreasing counter" $ do
        let recognize height k body =
              let code = shiftCode 2 k body
              in (\l -> (l.exitPC, l.counterSlot, l.written, l.mayRevert)) <$> loopAt4 code height
        assertEqual "one written slot" (Just (26, 2, 1, False)) $
          recognize 2 4 [0x5f, 0x90, 0x50]
        forM_ [ [0x5f, 0x91, 0x50] -- writes the counter
              , [0x5f, 0x5f, 0x52] -- writes memory
              , [0x5f], [0x50], [0x82, 0x50] -- imbalance or underflow
              , [0x60], [0x5f, 0x61, 0, 4, 0x57] -- truncated push or backward jump
              ] $ \body -> assertEqual (show body) Nothing (recognize 2 1 body)
        assertEqual "zero shift" Nothing (recognize 2 0 [])
        assertEqual "stack overflow" Nothing (recognize 1023 1 [])
    , QC.testProperty "summary includes the concrete exit stack" $
        QC.forAll (QC.choose (2, 15)) $ \slot ->
        QC.forAll (QC.choose (1, slot - 1)) $ \dest ->
        QC.forAll (QC.choose (1, 255)) $ \k ->
        QC.forAll (QC.frequency [(1, pure 0), (9, QC.chooseInteger (1, 2 ^ (256 :: Int) - 1))]) $ \n ->
        QC.ioProperty $ stToIO $ do
          let code = RuntimeCode (ConcreteRuntimeCode (shiftCode slot k [0x81, 0x8f + dest, 0x50]))
              before = map fromIntegral [1 .. slot - 1]
              stack x = before <> [x, 42]
              counter = Var "counter"
          vm <- makeVm @Concrete (defaultVMOpts @Concrete) { contract = initialContract code }
          end <- execStateT (exec defaultConfig) $
            vm & set (#state % #pc) 4 & set (#state % #stack) (stack (fromInteger n))
          sym <- loadEmptySymVM code (Lit 0) (mempty, [])
          out <- execStateT (exec1 defaultConfig { abstractShiftLoops = True }) $
            sym & set (#state % #pc) 4 & set (#state % #stack) (map Lit before <> [counter, Lit 42])
          let matches :: Expr EWord -> W256 -> Bool
              matches (ITE c (Var _) old) v = c == counter && (n /= 0 || old == Lit v)
              matches e v = e == Lit v
              kept = drop (fromIntegral dest)
          pure $ case end.result of
            Just VMSuccess{} -> out.state.pc == 26 && kept out.state.stack == kept (map Lit (stack 0))
              && length end.state.stack == length out.state.stack && and (zipWith matches out.state.stack end.state.stack)
            _ -> False
    , testCase "a shift in the body splits the first stack slot" $ do
        -- x = (x * x) >> 7. The loop has no other accumulator.
        Just loop <- pure $ loopAt4 (shiftCode 2 1 [0x80, 0x80, 0x02, 0x60, 7, 0x1c, 0x90, 0x50]) 2
        let accepts y = all ((== PBool True) . Expr.simplifyProp . mapProp atBoundary) $
              ShiftLoop.bounds loop [] [Var "x", Var "n"] [Lit y]
            atBoundary :: Expr a -> Expr a
            atBoundary (Var "x") = Lit 128
            atBoundary e = e
        assertBool "128 is unchanged" (accepts 128 && not (accepts 129))
    , testCase "bounds preserve a fixed point and admit wrapping products" $ do
        let accepts bits x a y = do
              loop <- loopAt4 (shiftCode 3 4 (scaledProducts bits)) 3
              let facts = ShiftLoop.bounds loop [] [Lit (2 ^ (bits + 1)), Lit x, Var "n"] [Lit a, Lit y]
              pure $ not (null facts) && all ((== PBool True) . Expr.simplifyProp) facts
        assertEqual "fixed point" (Just True) (accepts 7 128 256 128)
        assertEqual "cannot double" (Just False) (accepts 7 128 512 128)
        assertEqual "both products can wrap to zero" (Just True) (accepts 128 (2 ^ (128 :: Int)) 0 0)
    , QC.testProperty "inferred ranges contain concrete loop outputs" $
        QC.forAll (QC.choose (1, 254)) $ \bits ->
        QC.forAll (QC.choose (1, 255)) $ \k ->
        QC.forAll (QC.chooseInteger (0, 2 ^ (bits + 1) - 1)) $ \x ->
        QC.forAll (QC.chooseInteger (0, 2 ^ (256 :: Int) - 1)) $ \n ->
        checkBounds (shiftCode 3 k (scaledProducts bits)) [Lit (2 ^ (bits + 1)), Var "x"] (fromInteger x) (fromInteger n)
    , QC.testProperty "bounds include both sides of a comparison and its boundary" $
        QC.forAll (QC.elements [0x10, 0x11]) $ \cmp ->
        QC.forAll (QC.elements [[], [0x15]]) $ \invert ->
        QC.forAll (QC.choose (0, 255)) $ \pivot ->
        QC.forAll (QC.oneof [pure pivot, QC.choose (0, 255)]) $ \x ->
        QC.forAll (QC.choose (1, 255)) $ \k ->
        -- Conditionally halve x and increment the shift count.
        let cond = [0x60, pivot, 0x83, cmp] <> invert
            update = [0x60, 1, 0x83, 0x90, 0x1c, 0x92, 0x50, 0x60, 1, 0x81, 0x01, 0x90, 0x50]
            dest = 16 + fromIntegral (length cond + length update)
            body = cond <> [0x61, 0, dest, 0x57] <> update <> [0x5b]
        in checkBounds (shiftCode 4 k body) [Lit 0, Lit 17, Var "x"] (fromIntegral x) maxBound
    , testCase "the last digit is nonzero after at least eight halvings" $ do
        Just loop <- pure $ loopAt4 (digitLoop 1) 3
        let accepts n a = all ((== PBool True) . Expr.simplifyProp . mapProp (bind n)) $
              ShiftLoop.bounds loop [PLEq (Lit n) (Var "n")] [Lit 17, Lit 126, Var "n"] [Lit a, Lit 0]
            bind :: W256 -> Expr a -> Expr a
            bind n (Var "n") = Lit n
            bind _ e = e
        assertBool "the last digit copies zero" (accepts 257 0 && not (accepts 257 1))
        assertBool "shorter runs can still return one" (accepts 64 1)
    , QC.testProperty "last digit bounds include concrete outputs" $
        QC.forAll (QC.choose (1, 4)) $ \k ->
        QC.forAll (QC.chooseInteger (0, 63)) $ \x ->
        QC.forAll (QC.oneof [QC.chooseInteger (0, 512), QC.chooseInteger (256, 2 ^ (256 :: Int) - 1)]) $ \n ->
        checkBounds (digitLoop k) [Lit 17, And (Lit 63) (Var "x")] (fromInteger x) (fromInteger n)
    ]
  , testGroup "state-merging"
    -- Tests for ITE-based state merging during symbolic execution
    -- State merging combines multiple execution paths into a single path with ITE expressions
    [ testCase "merge-skips-folded-keccak-conditions" $ do
        vm <- stToIO $ loadEmptySymVM (RuntimeCode (ConcreteRuntimeCode "")) (Lit 0) (ConcreteBuf "", []) >>= freezeVM
        let bytes = word256Bytes 0x5eed1234
            h = Keccak (ConcreteBuf bytes)
            stack = [Lit 7]
            initial = vm & set (#state % #stack) stack
            step = error "concrete conditions must not trigger speculation"
        forM_ [Lit 0, Lit 1, h, Eq h (Lit (keccak' bytes)), Eq h (Lit (keccak' bytes + 1)), Lit maxBound, WAddr (LitAddr 0), WAddr (LitAddr 1)] $ \cond -> do
          (merged, result) <- stToIO $
            runStateT (Merge.tryMergeForwardJump testEnv.config step (const False) 0 2 cond stack) initial
          assertBool "leave concrete branches to the executor" (not merged)
          assertEqual "PC is unchanged" initial.state.pc result.state.pc
          assertEqual "stack is unchanged" stack result.state.stack
    , test "merge-folded-keccak-keeps-concrete-results" $ do
        let input = 0x5eed1234 :: W256
            digest = T.pack $ show (keccak' (word256Bytes input))
        Just c <- solcRuntime "C" [i|
          contract C {
            function f(uint256 x) external pure returns (uint256 result) {
              result = 7;
              if (keccak256(abi.encode(x)) != bytes32(${digest})) result = 42;
            }
          }
        |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        forM_ [(input, 7), (input + 1, 42)] $ \(arg, expected) -> do
          paths <- withDefaultSolver $ \s ->
            getExpr s c sig [show (into arg :: Integer)] defaultVeriOpts
          assertBoolM "execution finishes" (not (any Expr.isPartial paths))
          assertEqualM "the selected branch returns a literal" [Lit expected]
            [Expr.readWord (Lit 0) buf | Success _ _ buf _ <- paths]
    , testCase "merge-preserves-unchanged-stack-slots" $ do
        vm <- stToIO $ loadEmptySymVM (RuntimeCode (ConcreteRuntimeCode "")) (Lit 0) (ConcreteBuf "", []) >>= freezeVM
        let cond = Var "cond"
            untouched = Add (Lit 0) (Var "untouched")
            stack = [Var "value", untouched]
            step = do
              assign (#state % #pc) 2
              assign (#state % #stack) [Mul (Lit 0) (Var "value"), untouched]
        (merged, result) <- stToIO $ runStateT (Merge.tryMergeForwardJump testEnv.config step (const False) 0 2 cond stack) vm
        assertBool "symbolic branches still merge" merged
        assertEqual "only changed slots are simplified"
          [ITE cond (Var "value") (Lit 0), untouched] result.state.stack
    , testCase "merge-simple-branches" $ do
        -- Simple branching pattern that should be merged
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              unchecked {
              uint256 result = 1;
              if (x & 0x1 != 0) result = result * 2;
              if (x & 0x2 != 0) result = result * 3;
              assert(result > 0);
              }
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        noMerege <- runEnv testEnv { config = testEnv.config {mergeMaxBudget = 0}} $ do
          e <- withDefaultSolver $ \s -> getExpr s c sig [] defaultVeriOpts
          pure $ length e
        merge <- runEnv testEnv { config = testEnv.config {mergeMaxBudget = 1000}} $ do
          e <- withDefaultSolver $ \s -> getExpr s c sig [] defaultVeriOpts
          pure $ length e
        assertBoolM "Merging should reduce number of paths" (merge < noMerege)
     -- the overflow checks inside the branches are decided while speculating
     , testCase "merge-simple-branches-revert" $ do
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              uint256 result = 1;
              if (x & 0x1 != 0) result = result * 2;
              if (x & 0x2 != 0) result = result * 3;
              assert(result > 0);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        noMerege <- runEnv testEnv { config = testEnv.config {mergeMaxBudget = 0}} $ do
          e <- withDefaultSolver $ \s -> getExpr s c sig [] defaultVeriOpts
          pure $ length e
        merge <- runEnv testEnv { config = testEnv.config {mergeMaxBudget = 1000}} $ do
          e <- withDefaultSolver $ \s -> getExpr s c sig [] defaultVeriOpts
          pure $ length e
        assertBoolM "Merging should reduce number of paths" (merge < noMerege)
    , test "merge-finds-counterexample" $ do
        -- Merged paths should still find counterexamples
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              uint256 result = 1;
              if (x & 0x1 != 0) result = result * 2;
              if (x & 0x2 != 0) result = result * 3;
              // Bug: result == 6 when both bits are set
              assert(result != 6);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        (_, ret) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        assertBoolM "One counterexample should be found even with merging" (exactlyCex 1 ret)
    , test "merge-many-branches-unchecked" $ do
        -- Multiple branches with unchecked arithmetic
        -- 4 branches = 2^4 = 16 paths without merging
        -- With unchecked + merging, should be minimal paths
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              uint256 result = 1;
              unchecked {
                if (x & 0x1 != 0) result = result * 2;
                if (x & 0x2 != 0) result = result * 3;
                if (x & 0x4 != 0) result = result * 5;
                if (x & 0x8 != 0) result = result * 7;
              }
              assert(result > 0);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        paths <- withDefaultSolver $ \s -> getExpr s c sig [] defaultVeriOpts
        let numPaths = length paths
        -- Without merging: 16 paths. With unchecked + merging: should be <= 4
        liftIO $ assertBool ("Expected at most 4 paths with unchecked merging, got " ++ show numPaths) (numPaths <= 4)
    , test "merge-diamonds" $ do
        -- ternaries, with the underflow checks of each side decided by its condition
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 a, uint256 b, uint256 c) public pure {
              uint256 d = a > b ? a - b : b - a;
              uint256 e = b > c ? b - c : c - b;
              uint256 m = a > c ? a : c;
              assert(d <= a || d <= b);
              assert(e <= b || e <= c);
              assert(m >= a);
            }
          }
          |]
        let sig = Just (Sig "f(uint256,uint256,uint256)" [AbiUIntType 256, AbiUIntType 256, AbiUIntType 256])
        paths <- withDefaultSolver $ \s -> getExpr s c sig [] defaultVeriOpts
        liftIO $ assertEqual "one path through all three ternaries" 1 (length (filter Expr.isSuccess paths))
    , test "merge-diamond-finds-counterexample" $ do
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 a, uint256 b) public pure {
              uint256 d = a > b ? a - b : b - a;
              assert(d != 5);
            }
          }
          |]
        let sig = Just (Sig "f(uint256,uint256)" [AbiUIntType 256, AbiUIntType 256])
        (_, ret) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        assertBoolM "the merged ternary keeps its counterexample" (exactlyCex 1 ret)
    , test "merged-length-splits-at-memory-access" $ do
        -- the merged ternary sizes an array: unless memory accesses fork on it, every
        -- later allocation is at a symbolic offset and the loop never becomes concrete
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(bool two, uint256 x) public pure {
              uint256 n = two ? 2 : 1;
              uint256[] memory a = new uint256[](n);
              for (uint256 i = 0; i < a.length; i++) a[i] = x + i;
              uint256[] memory b = new uint256[](3);
              b[0] = x;
              bytes memory e = abi.encode(a, b);
              assert(e.length == 224 + 32 * n);
              assert(b[0] == x);
            }
          }
          |]
        let sig = Just (Sig "f(bool,uint256)" [AbiBoolType, AbiUIntType 256])
        (e, []) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        assertBoolM "The expression is partial" $ not $ any isPartial e
    , testCase "merge-decides-nested-branches" $ do
        let a = Var "a"
            b = Var "b"
            assumeGt = [Expr.simplifyProp (PNeg (PEq (Lit 0) (EVM.Types.GT a b)))]
            assumeNotGt = [Expr.simplifyProp (PEq (Lit 0) (EVM.Types.GT a b))]
        assertEqual "a literal" (Just True) (Merge.decide [] (Lit 3))
        assertEqual "the condition itself" (Just True) (Merge.decide assumeGt (EVM.Types.GT a b))
        assertEqual "its negation" (Just False) (Merge.decide assumeNotGt (EVM.Types.GT a b))
        assertEqual "the reverse of a strict order" (Just False) (Merge.decide assumeGt (EVM.Types.GT b a))
        assertEqual "anything else" Nothing (Merge.decide assumeGt (EVM.Types.GT a (Var "c")))
    , test "merge-with-unchecked-arithmetic" $ do
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 tick) public pure returns (uint256 ratio) {
              ratio = 0x100000000000000000000000000000000;
              unchecked {
                if (tick & 0x1 != 0) ratio = 0xfffcb933bd6fad37aa2d162d1a594001;
                if (tick & 0x2 != 0) ratio = (ratio * 0xfff97272373d413259a46990580e213a) >> 128;
                if (tick & 0x4 != 0) ratio = (ratio * 0xfff2e50f5f656932ef12357cf3c7fdcc) >> 128;
                if (tick & 0x8 != 0) ratio = (ratio * 0xffe5caca7e10e4e61c3624eaa0941cd0) >> 128;
              }
              assert(ratio > 0);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        (paths, []) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        let numPaths = length paths
        -- Without merging: 16 paths. With unchecked + merging: should be <= 4
        liftIO $ assertBool ("Expected at most 4 paths with unchecked merging, got " ++ show numPaths) (numPaths <= 4)
    , test "merge-counterexample-three-branches" $ do
        -- Find counterexample with 3 merged branches
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              uint256 result = 1;
              if (x & 0x1 != 0) result = result * 100;
              if (x & 0x2 != 0) result = result * 100;
              if (x & 0x4 != 0) result = result * 100;
              // Bug: result = 1000000 when all 3 bits are set
              assert(result < 1000000);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        (_, ret) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        assertBoolM "Expected a counterexample with merged branches" (exactlyCex 1 ret)
    , test "no-false-positive-nested-branches" $ do
        -- Verify that nested branches don't cause false positives
        -- This tests soundness: if both paths of a nested branch don't converge
        -- to the same point, merging should be disabled to avoid invalid states
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x, uint256 y) public pure {
              uint256 result = 1;
              // Nested branches that depend on different inputs
              if (x & 0x1 != 0) {
                if (y & 0x1 != 0) {
                  result = result * 2;
                } else {
                  result = result * 3;
                }
              }
              // result is either 1, 2, or 3
              assert(result == 1 || result == 2 || result == 3);
            }
          }
          |]
        let sig = Just (Sig "f(uint256,uint256)" [AbiUIntType 256, AbiUIntType 256])
        (_, []) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        pure ()
    , test "merge-simplify-zero-mul-in-loop" $ do
        -- Regression test: merging inside a loop where one branch multiplies by zero.
        -- Without simplification of merged ITE expressions, Mul (Lit 0) (ITE ...)
        -- accumulates unsimplified across loop iterations, causing unbounded memory growth.
        -- This is the pattern from ABDKMath64x64.pow(0, x).
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              uint256 base = 0;
              uint256 result = 0x100000000;
              unchecked {
                // Unrolled loop: 8 sequential conditional multiplications by zero.
                // Each creates an ITE where true-branch is Mul(result, 0) and false
                // leaves result unchanged. Without simplifying Mul(Lit 0, ITE(...))
                // to Lit 0 at merge time, the expression tree grows unboundedly.
                if (x & 0x1 != 0) result = result * base;
                base = base * base;
                if (x & 0x2 != 0) result = result * base;
                base = base * base;
                if (x & 0x4 != 0) result = result * base;
                base = base * base;
                if (x & 0x8 != 0) result = result * base;
                base = base * base;
                if (x & 0x10 != 0) result = result * base;
                base = base * base;
                if (x & 0x20 != 0) result = result * base;
                base = base * base;
                if (x & 0x40 != 0) result = result * base;
                base = base * base;
                if (x & 0x80 != 0) result = result * base;
              }
              // If any bit is set, result becomes 0; if x&0xff==0, result stays 0x100000000
              // Either way result <= 0x100000000
              assert(result <= 0x100000000);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        (_, ret) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        assertEqualM "Zero-mul loop merging works without expression blowup" [] ret
    , test "no-merge-with-memory-write" $ do
        -- Branches with memory writes should not cause issues
        Just c <- solcRuntime "C"
          [i|
          contract C {
            function f(uint256 x) public pure {
              uint256[] memory arr = new uint256[](2);
              arr[0] = 1;
              if (x & 0x1 != 0) {
                arr[1] = 2;
              }
              assert(arr[0] == 1);
            }
          }
          |]
        let sig = Just (Sig "f(uint256)" [AbiUIntType 256])
        (_, ret) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c sig [] defaultVeriOpts
        assertEqualM "Merging should not cause issues with memory writes" [] ret
    ]
  ]

exactlyCex :: Int -> [VerifyResult] -> Bool
exactlyCex n results = let numcex = sum $ map (fromEnum . isCex) results
  in numcex == n && length results == n

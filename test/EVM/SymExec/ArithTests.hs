{-# LANGUAGE QuasiQuotes #-}

module EVM.SymExec.ArithTests (tests, arithmeticTests) where

import Control.Monad.State.Strict
import Control.Monad (forM_)
import System.Timeout (timeout)
import Control.Monad.Reader (ReaderT)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.String.Here
import Data.Text (Text)
import Numeric.Natural (Natural)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.ExpectedFailure (ignoreTestBecause)
import Test.Tasty.QuickCheck qualified as QC

import EVM.ABI
import EVM.Expr qualified as Expr
import EVM.SMT.AbstractBase (saturate)
import EVM.SMT.AbstractLemmas (LemmaInst(DivisorSum, SignedProductRange, SignedMulOrder), collectLemmas)
import EVM.Solidity
import EVM.Solvers
import EVM.SymExec
import EVM.Types hiding (Env)
import EVM.Effects

import EVM.Test.Helpers

tests :: [TestTree]
tests =
  [ testGroup "Arith" (arithGroups True)
  , testGroup "Abstract-Arith"
    -- Unsigned div/mod exercise the abst_evm_bvudiv / abst_evm_bvurem
    -- uninterpreted functions and the two-phase refinement.
    [ testAbstractArith "udiv-by-one" $ do
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_udiv_by_one(uint256 a) external pure {
              uint256 result = a / 1;
              assert(result == a);
            }
          } |]
        (_, res) <- withShortBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testCase "quotient and signed factor order" $ do
        let x = SEx (Lit 7) (Var "x")
            y = SEx (Lit 7) (Var "y")
            d = Var "d"
            p = Mul x y
            q = Div p d
            neg t = Sub (Lit 0) t
            inputs = [PEq (SLT t (Lit 0)) (Lit 1) | t <- [x,y]]
                  <> [PLT (Lit 0) d, PEq (SLT p (Lit 0)) (Lit 0)]
        upper <- abstractPhase (PLEq (neg x) d : PLT (neg y) q : inputs)
        lower <- abstractPhase (PLEq d (neg x) : PLT q (neg y) : inputs)
        assertEqual "larger divisor" (Qed, PhaseAbstract) upper
        assertEqual "smaller divisor" (Qed, PhaseAbstract) lower
        (opposite, _) <- abstractPhase [PEq x (Lit (-2)), PEq y (Lit 3), PEq d (Lit 4), PLT (Lit 3) q]
        assertBool "a negative product is a large unsigned dividend" (isCex opposite)
        (zero, _) <- abstractPhase [PEq x (Lit 3), PEq y (Lit 4), PEq d (Lit 0), PEq q (Lit 0)]
        assertBool "division by zero stays possible" (isCex zero)
        let wide = SEx (Lit 19) (Var "wide")
        (wrapped, _) <- abstractPhase [PEq wide (Lit (2^(128::Int))), PEq d (Lit 1),
                                       PEq (Div (Mul wide wide) d) (Lit 0)]
        assertBool "a wrapped product loses its factor bounds" (isCex wrapped)
    , testCase "divisor and quotient sum" $ do
        let x = And (Lit 65535) (Var "x")
            y = And (Lit 65535) (Var "y")
            d = Var "d"
            p = Mul x y
            q = Div p d
            inputs = [PLT (Lit 0) d, PLEq x y]
            sums t = [v | DivisorSum _ _ v <- collectLemmas (saturate [PEq t (Lit 0)])]
        assertEqual "an unrelated addend gives no sum bound" [] (sums (Add x q))
        forM_ [Add d q, Add q d] $ \s -> do
          assertEqual "only the actual sum is bounded" [d] (sums (Div p s))
          lower <- abstractPhase (PLT s (Add x x) : inputs)
          assertEqual "the sum is at least twice the smaller factor" (Qed, PhaseAbstract) lower
          let h = SHR (Lit 1) s
              above k = Add y (SHR (Lit k) y)
          upper <- abstractPhase ([PLEq x d, PLEq d (above 2), PLT (above 4) h] <> inputs)
          assertEqual "a quarter of slack becomes at most a sixteenth" (Qed, PhaseAbstract) upper
        (outside, _) <- abstractPhase [PEq x (Lit 6), PEq y (Lit 6), PEq d (Lit 1), PEq (Add d q) (Lit 37)]
        assertBool "a small divisor can exceed the upper bound" (isCex outside)
        (zero, _) <- abstractPhase [PEq x (Lit 3), PEq y (Lit 4), PEq d (Lit 0), PEq (Add d q) (Lit 0)]
        assertBool "a zero divisor gives a zero sum" (isCex zero)
        let a = SEx (Lit 7) (Var "a")
        (negative, _) <- abstractPhase [PEq a (Lit (-1)), PEq y (Lit 1), PEq d (Lit 1),
                                       PEq (Add d (Div (Mul a y) d)) (Lit 0)]
        assertBool "a negative product can wrap the sum" (isCex negative)
        let wide = SEx (Lit 19) (Var "wide")
        assertEqual "a product that can wrap gives no sum bound" [] (sums (Add d (Div (Mul wide wide) d)))
    , testCase "quotients with independent divisors" $ do
        let a = Var "a"
            b = Var "b"
            c = Var "c"
            positive x = PLT (Lit 0) x
            small x = PLT x (Lit (2 ^ (255 :: Int)))
            assumptions = [positive b, positive c, small a, small b, small c]
        forM_ [Div, SDiv] $ \divide -> do
          let q = divide a b
              r = divide a c
          order <- abstractPhase (PLEq c q : PLT r b : assumptions)
          assertEqual "both comparisons test b*c <= a" (Qed, PhaseAbstract) order
          gap <- abstractPhase ([PLEq q c, PLEq b (Lit 17), PLEq (Lit 4) c,
                                 PLT (Add b (Lit 4)) r] <> assumptions)
          assertEqual "the gap times c is below b" (Qed, PhaseAbstract) gap
          forM_ [(29, 0, 7, 0, 4), (29, 7, 0, 4, 0), (84, 17, 4, 4, 21)] $ \(n,d,e,u,v) -> do
            (res, _) <- abstractPhase [PEq a (Lit n), PEq b (Lit d), PEq c (Lit e),
                                       PEq q (Lit u), PEq r (Lit v)]
            assertBool "zero divisors and the largest allowed gap remain possible" (isCex res)
    , testCase "compare ratios using an existing quotient" $ do
        let x = And (Lit 65535) (Var "x")
            y = And (Lit 255) (Var "y")
            z = Var "z"
            inputs = [PLT (Lit 0) x, PLT (Lit 0) y, PLT (Lit 0) z, PLT z (Lit 1000)]
        forM_ [Div, SDiv] $ \divide -> do
          let left = divide (Mul (Lit 3) x) y
              right = divide (Lit 15) z
              threshold = divide (Mul y (Lit 5)) x
          below <- abstractPhase (PLEq z threshold : PLT right left : inputs)
          above <- abstractPhase (PLT threshold z : PLT left right : inputs)
          assertEqual "ratios can round to a tie" (Qed, PhaseAbstract) below
          assertEqual "reverse order above the threshold" (Qed, PhaseAbstract) above
          let v = And (Lit 1023) (Var "v")
          symbolic <- abstractPhase ([PLEq z (divide (Mul y v) x), PLT (divide v z) (divide x y)] <> inputs)
          assertEqual "both factors can be symbolic" (Qed, PhaseAbstract) symbolic
          (zeroDivisor, _) <- abstractPhase
            [PEq x (Lit 1), PEq y (Lit 3), PEq z (Lit 0), PEq left (Lit 1), PEq right (Lit 0), PEq threshold (Lit 15)]
          assertBool "a zero divisor disables the comparison" (isCex zeroDivisor)
          let wide = Var "wide"
          (wrapped, _) <- abstractPhase
            [ PEq wide (Lit (2 ^ (254 :: Int) + 1)), PEq y (Lit 5), PEq z (Lit 1)
            , PEq (divide (SHL (Lit 2) wide) y) (Lit 0), PEq (divide (Mul y (Lit 5)) wide) (Lit 0)
            , PEq (divide (Lit 20) z) (Lit 20) ]
          assertBool "a wrapping shift cannot be factored out" (isCex wrapped)
    , testAbstractArith "udiv-by-zero" $ do
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_udiv_by_zero(uint256 a) external pure {
              // EVM div-by-zero yields 0; Solidity's `/` reverts, so use raw DIV
              uint256 result;
              assembly { result := div(a, 0) }
              assert(result == 0);
            }
          } |]
        (_, res) <- withShortBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "udiv-self" $ do
        -- symbolic divisor: a genuine abst_evm_bvudiv application
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_udiv_self(uint256 a) external pure {
              require(a != 0);
              uint256 result = a / a;
              assert(result == 1);
            }
          } |]
        (_, res) <- withShortBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "umod-by-one" $ do
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_umod_by_one(uint256 a) external pure {
              uint256 result = a % 1;
              assert(result == 0);
            }
          } |]
        (_, res) <- withShortBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "umod-range" $ do
        -- a % b < b for b != 0; needs the ground-truth refinement of bvurem
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_umod_range(uint256 a, uint256 b) external pure {
              require(b != 0);
              uint256 result = a % b;
              assert(result < b);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "udiv-le-dividend" $ do
        -- a / b <= a for b != 0; refines bvudiv (symbolic divisor)
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_udiv_le_dividend(uint256 a, uint256 b) external pure {
              require(b != 0);
              uint256 r = a / b;
              assert(r <= a);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "udiv-cex" $ do
        -- false property: div(a,b) can be 0 (e.g. a=0). The abstract path must
        -- still find a real counterexample after refinement.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_udiv_nonzero(uint256 a, uint256 b) external pure {
              require(b != 0);
              uint256 result = a / b;
              assert(result != 0);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected counterexample" (any isCex res)
    , testAbstractArith "vault-preview-shares" $ do
        -- ERC-4626-style share pricing in 64.64 fixed point:
        --   shares = (assets * 2^64) / price
        -- When each share costs at least 1.0 (price >= 2^64), a deposit can
        -- never mint more shares than assets. The power-of-two dividend
        -- (assets << 64) lets the shift-bounds encoding discharge this without
        -- the bvudiv theory; native bvudiv leaves the solver at "unknown".
        Just c <- solcRuntime "C" [i|
          contract C {
            function previewShares(uint256 assets, uint256 price) internal pure returns (uint256 shares) {
              shares = (assets << 64) / price;
            }
            function prove_vault_no_inflation(uint256 assets, uint256 price) external pure {
              require(price >= (1 << 64));   // >= 1.0 per share
              require(assets < (1 << 128));  // assets << 64 stays within 256 bits
              uint256 shares = previewShares(assets, price);
              assert(shares <= assets);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    ]
  -- x == (x * d) / d is encoded with bvumulo instead of the division
  , testGroup "Checked-Mul-Encoding" $ flip concatMap [Bitwuzla, Z3, CVC5] $ \solver ->
    let
      x = Var "x"
      d = Var "d"
      check a b = PEq a (Div (Mul a b) b)
      sat props = runEnv (Env { config = testEnv.config { simp = False } }) $
        withSolvers solver 1 (Just 30) defMemLimit $ \s -> checkSatWithProps s props
      name n = n <> "-" <> show solver
    in
    [ testCase (name "checked-mul-overflow") $ do
        res <- sat [check x d, PGT x (Lit (2^(128 :: Int))), PGT d (Lit (2^(128 :: Int)))]
        assertEqual "the check fails on overflow" Qed res
    , testCase (name "checked-mul-zero-divisor") $ do
        res <- sat [check x d, PEq d (Lit 0), PGT x (Lit 0)]
        assertEqual "(x * 0) / 0 is 0" Qed res
    , testCase (name "checked-mul-no-overflow") $ do
        res <- sat [PNeg (check x d), PLT x (Lit 1000), PLT d (Lit 1000), PGT d (Lit 0)]
        assertEqual "the check holds without overflow" Qed res
    , testCase (name "checked-mul-cex") $ do
        res <- sat [PNeg (check x d), PEq x (Lit (2^(255 :: Int)))]
        assertBool "the check can fail" (isCex res)
    -- literals folded: 100 == (100c * y) / (c * y)
    , testCase (name "checked-mul-folded") $ do
        let y = Var "y"
            c = 8539408935947150350830
            foldedCheck = PEq (Lit 100) (Div (Mul (Lit (100 * c)) y) (Mul (Lit c) y))
        noOverflow <- sat [PNeg foldedCheck, PLT y (Lit 1000), PGT y (Lit 0)]
        assertEqual "the folded check holds without overflow" Qed noOverflow
        -- c * y must not wrap for 100 * (c * y) to overflow
        overflow <- sat [foldedCheck, PGT y (Lit (2^(177 :: Int))), PLT y (Lit (2^(182 :: Int)))]
        assertEqual "the folded check fails on overflow" Qed overflow
    ]
  , testCase "smt-branch-timeout" $ do
      -- factoring a product of two 64-bit primes is far beyond the 1s branch timeout
      let x = Var "x"
          y = Var "y"
          n = 17324573639174612641 * 16789950873655392269
          props = [PEq (Mul x y) (Lit n), PGT x (Lit 1), PGT y (Lit 1), PLT x (Lit (2^(64 :: Int))), PLT y (Lit (2^(64 :: Int)))]
          env = Env { config = testEnv.config { smtBranchTimeout = Just 1 } }
      res <- timeout 60_000_000 $ runEnv env $ withSolvers Bitwuzla 1 (Just 300) defMemLimit $ \s -> checkBranchSat s props
      case res of
        Nothing -> assertFailure "the branch query ignored the branch timeout"
        Just r -> assertBool ("expected unknown, got " <> show r) (isUnknown r)
  , testGroup "MulMod-Abstraction"
    [ testCase "bounded-product-collapses" $ do
        let x = Var "x"; y = Var "y"; c = Var "c"
            bounds = [PLT x (Lit (2^(128 :: Int))), PLT y (Lit (2^(128 :: Int))), PGT c (Lit 0)]
        res <- abstractPhase (PNeg (PEq (MulMod x y c) (Mod (Mul x y) c)) : bounds)
        assertEqual "Must collapse before refinement" (Qed, PhaseAbstract) res
    , testCase "max-modulus-collapses" $ do
        let x = Var "x"; y = Var "y"
            bounds = [PLT x (Lit (2^(128 :: Int))), PLT y (Lit (2^(128 :: Int)))]
        forM_ [x, Lit 7] $ \factor -> do
          res <- abstractPhase (PNeg (PEq (MulMod factor y (Lit maxBound)) (Mul factor y)) : bounds)
          assertEqual "Must use the goal's product encoding" (Qed, PhaseAbstract) res
    , testCase "quotient product collapses before refinement" $ do
        let x = Var "x"; y = Var "y"; h = Var "h"; f = Var "f"
            m = Lit maxBound
            check q factor guards = do
              let prod = Mul factor q
                  residue = ITE (Eq prod m) (Lit 0) prod
              res <- abstractPhase (PNeg (PAnd (PLEq prod x) (PEq (MulMod q factor m) residue)) : guards)
              assertEqual "bounded product in either order" (Qed, PhaseAbstract) res
        check (Div x y) y []
        let q = Div x (Lit 3)
        check (Sub q h) f [PLEq h q, PLEq f (Lit 3)]
    , testCase "quotient product guards preserve concrete witnesses" $ do
        let x = Var "x"; f = Var "f"; h = Var "h"; m = Lit maxBound
            q = Sub (Div x (Lit 3)) h
        forM_ [(6, 4, 0, 8), (6, 2, 3, 0), (maxBound, 3, 0, 0)] $ \(v, factor, delta, residue) -> do
          (res, _) <- abstractPhase [PEq x (Lit v), PEq f (Lit factor), PEq h (Lit delta),
                                     PEq (MulMod f q m) (Lit residue)]
          assertBool "exact witness survives abstraction" (isCex res)
    , testCase "product and quotient upper bounds before refinement" $ do
        let x = Var "x"; y = Var "y"; z = Var "z"
            limit = 2 ^ (128 :: Int) - 1
        res <- abstractPhase [PLEq x (Lit limit), PLEq y (Lit limit),
                              PGT (Div (Mul x y) z) (Lit (limit * limit))]
        assertEqual "division including by zero preserves the bound" (Qed, PhaseAbstract) res
        (outside, _) <- abstractPhase [PEq x (Lit maxBound), PEq y (Lit 1),
                                       PGT (Mul x y) (Lit (limit * limit))]
        assertBool "the bound needs both operands to fit in uint128" (isCex outside)
    , testCase "zero-modulus" $ do
        res <- abstractPhase
          [ PNeg (PEq (MulMod (Var "x") (Var "y") (Var "c")) (Lit 0))
          , PEq (Var "c") (Lit 0) ]
        assertEqual "EVM MULMOD by zero is zero" (Qed, PhaseAbstract) res
    , testCase "refinement-keeps-full-product" $ do
        let x = Var "x"; y = Var "y"; c = Var "c"
            inputs = [PEq x (Lit (2^(200 :: Int))), PEq y (Lit (2^(100 :: Int))), PEq c (Lit 13)]
            counterexampleQuery value = PNeg (PEq (MulMod x y c) (Lit value)) : inputs
        exact <- abstractPhase (counterexampleQuery 1)
        assertEqual "2^300 mod 13 is 1, with no product truncation" (Qed, PhaseRefined) exact
        (wrong, phase) <- abstractPhase (counterexampleQuery 2)
        assertBool "A false property must retain its counterexample" (isCex wrong)
        assertEqual "Counterexamples require exact MULMOD" PhaseRefined phase
    , testCase "roundtrip-conditional-branches" $ do
        let x = Var "x"; a = Var "a"; b = Var "b"; cond = Var "cond"
            productXY = Mul x a
            branches = [ ITE cond (Div productXY b) (Lit 100)
                       , Div (ITE cond productXY (Lit 100)) b ]
            bound quotient = PGT (Div (Mul quotient b) a) x
            bounds = [PLT x (Lit (2^(128 :: Int))), PLT a (Lit (2^(128 :: Int))), PGT a (Lit 0)]
            inputs = [PEq x (Lit 1), PEq a (Lit 2), PEq b (Lit 2)]
        forM_ branches $ \quotient -> do
          selected <- abstractPhase (bound quotient : PEq cond (Lit 1) : bounds)
          assertEqual "The matching branch obeys the round-trip bound" (Qed, PhaseAbstract) selected
          (other, _) <- abstractPhase (bound quotient : PEq cond (Lit 0) : inputs)
          assertBool "The other branch must not inherit that bound" (isCex other)
    ]
  , testGroup "Mul-Abstraction"
    -- Symbolic*symbolic multiplication is abstracted as an uninterpreted
    -- function (abst_evm_bvmul) with sound lemmas (commutativity, 0/1
    -- identities, quotient*divisor<=dividend, no-overflow-guarded monotonicity)
    -- during the proof phase. An abstract counterexample is checked again with
    -- exact multiplication before it is returned.
    [ testCase "signed-product-mixed-widths" $ do
        let x = SEx (Lit 2) (Var "x")
            y = SEx (Lit 27) (Var "y")
            p = Mul x y
        bound <- abstractPhase [PEq (SLT (Lit (2^(246::Int))) p) (Lit 1)]
        assertEqual "the largest product is attained at both minima" (Qed, PhaseAbstract) bound
        sign <- abstractPhase [ PEq (SLT x (Lit 0)) (Lit 1), PEq (SLT (Lit 0) y) (Lit 1)
                              , PEq (SLT p (Lit 0)) (Lit 0) ]
        assertEqual "opposite signs" (Qed, PhaseAbstract) sign
    , testCase "signed-product-overflow" $ do
        let x = Var "x"
            y = Var "y"
            p = Mul (SEx (Lit 12) x) (SAR (Lit 103) y)
            signBit = Lit (2^(255::Int))
        (r, _) <- abstractPhase [PEq x (Lit (2^(103::Int))), PEq y signBit, PEq p signBit]
        assertBool "the product of two negatives can wrap to the signed minimum" (isCex r)
    , testCase "signed-product-order" $ do
        let a = SEx (Lit 4) (Var "a")
            z = SAR (Lit 91) (Var "z")
            holds e = PEq e (Lit 1)
        forM_ [SEx (Lit 7) (Var "b"), Lit (-17), Lit 37] $ \b -> do
          let less = holds (SLT (Mul z a) (Mul b z))
          reversed <- abstractPhase [holds (SLT a b), holds (SLT z (Lit 0)), less]
          assertEqual "negative multiplier reverses order" (Qed, PhaseAbstract) reversed
          preserved <- abstractPhase [holds (SGT a b), holds (SGT z (Lit 0)), less]
          assertEqual "positive multiplier preserves order" (Qed, PhaseAbstract) preserved
        let c = Lit (2^(254::Int))
        (wrapped, _) <- abstractPhase [PEq a (Lit 1), PEq z (Lit 2), holds (SLT a c),
                                        holds (SGT (Mul a z) (Mul c z))]
        assertBool "the comparison product may wrap independently" (isCex wrapped)
    , testCase "roundoff after moving a factor through division" $ do
        let x = And (Lit 65535) (Var "x")
            q = SDiv x (Lit 3)
            gap byte = Sub (SDiv (Mul (Lit 7) x) (Lit 3)) (Mul (Lit 7) (SEx (Lit byte) q))
            magnitude t = ITE (SLT t (Lit 0)) (Sub (Lit 0) t) t
        bound <- abstractPhase [PEq (SEx (Lit 3) q) q, PLT (Lit 7) (magnitude (gap 3))]
        assertEqual "each division discards less than one unit" (Qed, PhaseAbstract) bound
        (rounded, _) <- abstractPhase [PEq x (Lit 2), PEq (gap 3) (Lit 4)]
        assertBool "the two expressions can differ" (isCex rounded)
        (narrow, _) <- abstractPhase [PEq x (Lit 600), PLT (Lit 7) (magnitude (gap 0))]
        assertBool "a narrowing cast can invalidate the bound" (isCex narrow)
    , testCase "roundoff with a zero multiplier" $ do
        let x = SEx (Lit 2) (Var "x")
            y = Var "y"
            scale t = Mul x (SEx (Lit 2) t)
            gap = Sub (scale (SDiv y (Lit 4))) (scale (SAR (Lit 2) y))
        (res, _) <- abstractPhase [PEq x (Lit 0), PEq y (Lit (-5)), PEq gap (Lit 0)]
        assertBool "both error bounds can vanish" (isCex res)
    , testCase "roundoff division guards" $ do
        let x = Var "x"
            q = SEx (Lit 2) (SDiv x (Lit 3))
            gap = Sub (SDiv (Lit 70) q) (SDiv (Lit 210) x)
            signBit = Lit (2^(255::Int))
            wrapped = Sub (SDiv (SDiv x (Lit (-1))) (Lit (-2))) (SDiv x (Lit 2))
        forM_ [(2, -105), (4, 18)] $ \(v, d) -> do
          (res, _) <- abstractPhase [PEq x (Lit v), PEq gap (Lit d)]
          assertBool "a rounded divisor can be zero or as small as its error" (isCex res)
        (res, _) <- abstractPhase [PEq x signBit, PEq wrapped signBit]
        assertBool "signed division by -1 can overflow" (isCex res)
    , testCase "roundoff requires equal exact values and unwrapped products" $ do
        let x = SEx (Lit 19) (Var "x")
            k = Lit (2^(128::Int))
            gap = Sub (SDiv (Mul k x) (Lit 4)) (Mul k (SEx (Lit 19) (SDiv x (Lit 4))))
        (wrapped, _) <- abstractPhase [PEq x k, PEq gap (Lit (negate (2^(254::Int))))]
        assertBool "only the product before division wraps" (isCex wrapped)
        let unequal = Sub (SDiv x (Lit 3)) (SDiv x (Lit 5))
        (different, _) <- abstractPhase [PEq x (Lit 90), PEq unequal (Lit 12)]
        assertBool "the rational coefficients must agree" (isCex different)
    , testCase "mul-linearity" $ do
        let x = Var "x"
            y = Var "y"
            z = Var "z"
            mismatch op cast = PNeg (PEq (Mul (cast (op y z)) x) (op (Mul x y) (Mul z x)))
        forM_ [Add, Sub] $ \op -> do
          res <- abstractPhase [mismatch op id]
          assertEqual "linearity holds even on overflow" (Qed, PhaseAbstract) res
        (cast, _) <- abstractPhase [PEq x (Lit 3), PEq y (Lit 127), PEq z (Lit 1), mismatch Add (SEx (Lit 0))]
        assertBool "the sum must survive narrowing" (isCex cast)
    , testCase "mul-magnitude" $ do
        let a = Var "a"
            b = Var "b"
            x = And (Lit 65535) a
            y = And (Lit 255) b
        res <- abstractPhase [PLEq (Lit 37) x, PLEq (Lit 18) y, PLT (Mul x y) (Lit 512)]
        assertEqual "the leading bits give a lower bound" (Qed, PhaseAbstract) res
        upper <- abstractPhase [PLT x (Lit 64), PLT y (Lit 32), PLEq (Lit 2048) (Mul x y)]
        assertEqual "the leading bits also give an upper bound" (Qed, PhaseAbstract) upper
        let wide = Mul (SEx (Lit 21) a) (SEx (Lit 10) b)
        (wrap, _) <- abstractPhase [PEq a (Lit (2^(171::Int))), PEq b (Lit (2^(85::Int))), PEq wide (Lit 0)]
        assertBool "nonzero factors may give zero on overflow" (isCex wrap)
    , testCase "mul-quotient-remainder" $ do
        let v = Var "v"
            x = Var "x"
            gap m d q = Sub (Mul v m) (Mul (Lit d) (Mul m q))
            a = And (Lit 255) x
        forM_ [(7, Div v (Lit 7)), (32, SHR (Lit 5) v), (2048, SAR (Lit 11) v)] $ \(d,q) -> do
          res <- abstractPhase [PLT (Mul a (Lit d)) (gap a d q)]
          assertEqual "the product of the remainder is bounded" (Qed, PhaseAbstract) res
        let beyond d q = PLT (Mul x (Lit d)) (gap x d q)
        (cast, _) <- abstractPhase [PEq x (Lit 2), PEq v (Lit 256), beyond 2 (SEx (Lit 0) (SHR (Lit 1) v))]
        assertBool "the quotient must survive narrowing" (isCex cast)
        (wrap, _) <- abstractPhase [PEq x (Lit (2^(254::Int))), PEq v (Lit 3), beyond 4 (SHR (Lit 2) v)]
        assertBool "a wrapping upper bound cannot be used" (isCex wrap)
    , testCase "quotients-share-full-product" $ do
        let a = And (Lit 255) (Var "a")
            b = And (Lit 255) (Var "b")
            v = Var "v"
            left = Mul a (Div (Mul v b) (Lit 7))
            right = Mul b (SHR (Lit 3) (Mul v a))
            gap = Sub (Mul (Lit 7) left) (Mul (Lit 8) right)
        res <- abstractPhase [PEq (SLT (Lit (8*255)) gap) (Lit 1)]
        assertEqual "both divisions discard part of a*b*v" (Qed, PhaseAbstract) res
    , testCase "mul-negation" $ do
        let x = Var "x"
            y = Var "y"
            neg = Sub (Lit 0)
            p = Mul x y
        forM_ [(Mul (neg y) x, neg p), (Mul (neg x) (neg y), p)] $ \(lhs, rhs) -> do
          res <- abstractPhase [PNeg (PEq lhs rhs)]
          assertEqual "negation distributes modulo 2^256" (Qed, PhaseAbstract) res
        let narrowed = Mul (SEx (Lit 0) (neg x)) y
        (wrapped, _) <- abstractPhase [PEq x (Lit (-128)), PEq y (Lit 3), PNeg (PEq narrowed (neg p))]
        assertBool "negating int8 min and narrowing changes the result" (isCex wrapped)
    , testCase "sdiv-remainder" $ do
        let a = Var "a"
            b = Var "b"
            q = SDiv a b
            r = Sub a (Mul b q)
            negative x = SLT x (Lit 0)
            magnitude x = ITE (negative x) (Sub (Lit 0) x) x
            sign = POr (PEq r (Lit 0)) (PEq (negative r) (negative a))
            nonzero = PNeg (PEq b (Lit 0))
        signed <- abstractPhase [nonzero, PNeg sign]
        assertEqual "a nonzero remainder has the dividend's sign" (Qed, PhaseAbstract) signed
        bound <- abstractPhase [nonzero, PEq a (SEx (Lit 2) a), PEq b (SEx (Lit 1) b),
                                PNeg (PLT (magnitude r) (magnitude b))]
        assertEqual "remainder magnitude is below the divisor magnitude" (Qed, PhaseAbstract) bound
        let minSigned = 2 ^ (255 :: Int)
        forM_ [(7, 0, 7), (minSigned, -1, 0), (-17, 5, -2), (-17, minSigned, -17)] $ \(x, y, v) -> do
          (exact, _) <- abstractPhase [PEq a (Lit x), PEq b (Lit y), PEq r (Lit v)]
          assertBool "the concrete remainder must stay possible" (isCex exact)
        (narrowed, _) <- abstractPhase [PEq a (Lit 258), PEq b (Lit 2),
                                       PEq (Mul (SEx (Lit 0) q) b) (Lit (-254))]
        assertBool "the bound needs the original quotient" (isCex narrowed)
    , QC.testProperty "signed-product-concrete-range" $
        let wordUpTo n = fromInteger <$> QC.chooseInteger (0, n) :: QC.Gen W256
            anyWord = wordUpTo (toInteger (maxBound :: W256))
            operand x = do
              v <- anyWord
              byte <- wordUpTo 33
              n <- wordUpTo 260
              m <- Expr.shr n <$> anyWord
              QC.elements [ (SEx (Lit byte) x, Expr.sex byte v), (SAR (Lit n) x, Expr.sar n v)
                          , (SHR (Lit n) x, Expr.shr n v), (And (Lit m) x, Expr.and m v)
                          , (And x (Lit m), Expr.and v m) ]
            signed v = if Expr.slt v (0 :: W256) == 1 then toInteger v - 2^(256::Int) else toInteger v
        in QC.forAll (operand (Var "x")) $ \(a,x) ->
           QC.forAll (operand (Var "y")) $ \(b,y) ->
           QC.forAll (fromInteger <$> QC.chooseInteger (-1000000,1000000)) $ \c ->
             let facts = collectLemmas (saturate [PEq (Mul a b) (Lit 0), PEq (SLT a (Lit c)) (Lit 1)])
                 p = signed x * signed y
                 ranges = [(l,h) | SignedProductRange _ _ l h <- facts]
                 orders = [() | SignedMulOrder{} <- facts]
                 q = signed (c * y)
             in not (null ranges || null orders) QC.==>
                all (\(l,h) -> signed l <= p && p <= signed h) ranges &&
                q == signed c * signed y &&
                signum (p - q) == signum (signed x - signed c) * signum (signed y)
    , testAbstractArith "mul-monotone" $ do
        -- a1 <= a2 => a1*c <= a2*c, under no-overflow (mul-monotonicity lemma)
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_mul_monotone(uint256 a1, uint256 a2, uint256 k) external pure {
              require(a1 < (1<<128) && a2 < (1<<128) && k < (1<<128));
              require(a1 <= a2);
              uint256 p1; uint256 p2;
              assembly { p1 := mul(a1, k)  p2 := mul(a2, k) }
              assert(p1 <= p2);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    -- the refinement proves the identities too, so only the phase shows the
    -- lemma at work
    , testCase "mul-by-zero" $ do
        res <- abstractPhase [PNeg (PEq (Mul (Var "x") (Var "y")) (Lit 0)), PEq (Var "y") (Lit 0)]
        assertEqual "x*0 == 0 must not need the refinement" (Qed, PhaseAbstract) res
    , testCase "mul-by-one" $ do
        res <- abstractPhase [PNeg (PEq (Mul (Var "x") (Var "y")) (Var "x")), PEq (Var "y") (Lit 1)]
        assertEqual "x*1 == x must not need the refinement" (Qed, PhaseAbstract) res
    , testCase "mul-refinement-rejects-spurious-cex" $ do
        let env = Env { config = testEnv.config { abstractArith = True, simp = False } }
            x = Var "x"
            y = Var "y"
            productIs n = PEq (Mul x y) (Lit n)
            inputs = [PEq x (Lit 2), PEq y (Lit 3)]
        runEnv env $ do
          res <- withShortBitwuzlaSolver $ \s -> checkSatWithProps s (PNeg (productIs 6) : inputs)
          assertEqualM "Must be QED after multiplication refinement" Qed res
    -- storage decomposition rewrites the mapping read in the goal, so ground
    -- truth built from the raw props would not cover the goal's product
    , testCase "mul-refinement-covers-decomposed-storage" $ do
        let env = Env { config = testEnv.config { abstractArith = True } }
            x = Var "x"
            v = SLoad (Expr.MappingSlot (BS.replicate 64 0) (Var "k")) (AbstractStore (SymAddr "c") Nothing)
            -- v, x in [2,3]: not single values, so the simplifier cannot fold the
            -- product into a constant multiplication, and it can never be 5
            inputs = [PGT v (Lit 1), PLT v (Lit 4), PGT x (Lit 1), PLT x (Lit 4)]
        runEnv env $ do
          res <- withShortBitwuzlaSolver $ \s -> checkSatWithProps s (PEq (Mul v x) (Lit 5) : inputs)
          assertEqualM "Must be QED after multiplication refinement" Qed res
    , testCase "mul-refinement-returns-real-cex" $ do
        let env = Env { config = testEnv.config { abstractArith = True, simp = False } }
            x = Var "x"
            y = Var "y"
            productIs n = PEq (Mul x y) (Lit n)
            inputs = [PEq x (Lit 2), PEq y (Lit 3)]
        runEnv env $ do
          res <- withShortBitwuzlaSolver $ \s -> checkSatWithProps s (PNeg (productIs 7) : inputs)
          liftIO $ assertBool "Expected a refined counterexample" (isCex res)
    , testCase "signed-zero-divisor-refinement-preserves-cex" $ do
        let env = Env { config = testEnv.config { abstractArith = True, simp = False } }
            x = Var "x"
            divisor = Var "divisor"
            expression = Add (SDiv x divisor) (SMod x divisor)
            inputs = [PEq x (Lit 0xe392), PEq divisor (Lit 0)]
        runEnv env $ do
          res <- withShortBitwuzlaSolver $ \s ->
            checkSatWithProps s (PNeg (PEq expression (Lit 1)) : inputs)
          liftIO $ assertBool "Expected a signed zero-divisor counterexample" (isCex res)
    , testAbstractArith "div-mul-link" $ do
        -- (x/y)*y <= x for y != 0 (div x mul link lemma; needs commutativity)
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_div_mul_link(uint256 x, uint256 y) external pure {
              require(y != 0);
              uint256 q; uint256 p;
              assembly { q := div(x, y)  p := mul(q, y) }
              assert(p <= x);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "vault-shares-monotonic" $ do
        -- ERC-4626: more assets deposited => at least as many shares. Provable
        -- WITH abstraction, native solving times out (unknown).
        Just c <- solcRuntime "C" [i|
          contract C {
            uint256 public totalAssets;
            uint256 public totalShares;
            function prove_shares_monotonic(uint256 a1, uint256 a2) external view {
              require(totalAssets != 0);
              require(a1 < (1<<128) && a2 < (1<<128) && totalShares < (1<<128));
              require(a1 <= a2);
              uint256 ts = totalShares; uint256 ta = totalAssets;
              uint256 s1; uint256 s2;
              assembly { s1 := div(mul(a1, ts), ta)  s2 := div(mul(a2, ts), ta) }
              assert(s1 <= s2);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED with abstraction" [] res
    , testAbstractArith "mul-overflow-cex" $ do
        -- Unbounded monotonicity is false because raw multiplication wraps.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_mul_monotone_overflow(uint256 a1, uint256 a2, uint256 k) external pure {
              require(a1 <= a2);
              uint256 p1; uint256 p2;
              assembly { p1 := mul(a1, k)  p2 := mul(a2, k) }
              assert(p1 <= p2);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected an overflow counterexample" (any isCex res)
    , testAbstractArith "mul-uint256-monotone-cex" $ do
        -- Same lemma shape as the uint128-bounded proof, but with full-width
        -- uint256 inputs. The 128-bit no-overflow guard must not be assumed from
        -- the type alone; exact refinement exposes the overflow counterexample.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_mul_uint256_monotone(uint256 a1, uint256 a2, uint256 k) external pure {
              require(a1 <= a2);
              uint256 p1; uint256 p2;
              assembly { p1 := mul(a1, k)  p2 := mul(a2, k) }
              assert(p1 <= p2);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected a uint256 overflow counterexample" (any isCex res)
    , testAbstractArith "roundtrip-no-inflation" $ do
        -- The cross-divisor round-trip convertToAssetValue(convertToShares(x)),
        -- i.e. ((x*ts)/ta)*ta/ts <= x, is the stateless core of inflation-attack
        -- safety: converting a value to shares and back never yields more than
        -- you started with. It needs two nested divisions to be related, which
        -- the cancellation synthesis (the synthetic (x*ts)/ts term plus div
        -- monotonicity) discharges. SOUND: shares*ta <= x*ts (div-mul-link), so
        -- floor(shares*ta/ts) <= floor(x*ts/ts) = x.
        Just c <- solcRuntime "C" [i|
          contract C {
            uint256 public totalAssets;
            uint256 public totalShares;
            function prove_roundtrip(uint256 assets) external view {
              require(totalAssets != 0 && totalShares != 0);
              require(assets < (1<<128) && totalShares < (1<<128) && totalAssets < (1<<128));
              uint256 ts = totalShares; uint256 ta = totalAssets;
              uint256 shares; uint256 outv;
              assembly { shares := div(mul(assets, ts), ta)  outv := div(mul(shares, ta), ts) }
              assert(outv <= assets);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "div-cex-preserved" $ do
        -- No symbolic*symbolic mul is present, so no multiplication refinement
        -- is needed to return the real counterexample.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_div_cex(uint256 a, uint256 b) external pure {
              require(b != 0);
              uint256 q; assembly { q := div(a, b) }
              assert(q != 0);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected counterexample" (any isCex res)
    , testAbstractArith "constmul-cex-preserved" $ do
        -- Multiplication by a constant is NOT abstracted, so a real
        -- counterexample is still reported.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_constmul_cex(uint256 x) external pure {
              require(x < (1<<128));
              uint256 p; assembly { p := mul(x, 3) }
              assert(p != 6);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected counterexample" (any isCex res)
    , testAbstractArith "div-divisor-monotone" $ do
        -- a bigger divisor yields a smaller-or-equal quotient (div anti-monotonicity)
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_divisor_monotone(uint256 amt, uint256 p1, uint256 p2) external pure {
              require(p1 != 0 && p2 != 0);
              require(p1 <= p2);
              uint256 q1; uint256 q2;
              assembly { q1 := div(amt, p1)  q2 := div(amt, p2) }
              assert(q2 <= q1);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "muldiv-fee-cap" $ do
        -- a fee of feeBps/10000 never exceeds the principal (mulDiv bound)
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_fee_le(uint256 amount, uint256 feeBps) external pure {
              require(amount < (1<<128) && feeBps <= 10000);
              uint256 fee; assembly { fee := div(mul(amount, feeBps), 10000) }
              assert(fee <= amount);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "muldiv-fee-uncapped-cex" $ do
        -- Without the feeBps <= 100% bound the property is false.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_fee_uncapped(uint256 amount, uint256 feeBps) external pure {
              require(amount < (1<<128));
              uint256 fee; assembly { fee := div(mul(amount, feeBps), 10000) }
              assert(fee <= amount);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected an uncapped fee counterexample" (any isCex res)
    , testAbstractArith "constmul-div-monotone" $ do
        -- (v * 1e27) / rate is monotonic in v. The dividend is a multiplication
        -- by a large literal (1e27), which stays a native bvmul; const-mul
        -- monotonicity lets the solver order the two dividends without
        -- bit-blasting that multiply, which is otherwise the bottleneck.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_constmul_div_monotone(uint256 v1, uint256 v2, uint256 rate) external pure {
              require(rate != 0);
              require(v1 <= v2 && v2 < (1<<80));
              uint256 a1; uint256 a2;
              assembly {
                a1 := div(mul(v1, 1000000000000000000000000000), rate)
                a2 := div(mul(v2, 1000000000000000000000000000), rate)
              }
              assert(a1 <= a2);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testCase "constant-factor-roundtrip" $ do
        let x = Var "x"; y = Var "y"
            c = 10 ^ (40 :: Int)
            bounds = [PLEq x (Lit (maxBound `div` c))]
        -- c exceeds the direct round-trip lemma's 128-bit bound.
        forM_ [Mul (Lit c) x, Mul x (Lit c)] $ \productXY -> do
          let result = Div (Mul (Div productXY y) y) (Lit c)
          res <- abstractPhase (PGT result x : bounds)
          assertEqual "Synthetic (c*x)/c must close the round trip" (Qed, PhaseAbstract) res
    , testAbstractArith "const-cancel" $ do
        -- (x * c) / c == x for a literal c (const-cancellation lemma). The
        -- multiply by c stays a native bvmul but the divide is abstracted
        -- (uninterpreted), so without the lemma this identity is not provable.
        -- This is what discharges precision-scaling wrappers like
        -- `amount * 1e18 / 1e18` that otherwise block round-trip properties.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_const_cancel(uint256 x) external pure {
              require(x < (1<<128));
              uint256 y; assembly { y := div(mul(x, 1000000000000000000), 1000000000000000000) }
              assert(y == x);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "const-cancel-scaled" $ do
        -- generalized const-cancel: (c1*x)/c2 == (c1/c2)*x when c2 | c1.
        -- (x*1e18)/1e6 == x*1e12 — discharges lossless precision scaling between
        -- different decimals (e.g. _getUsdcValue).
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_const_cancel_scaled(uint256 x) external pure {
              require(x < (1<<80));
              uint256 y; uint256 z;
              assembly { y := div(mul(x, 1000000000000000000), 1000000)  z := mul(x, 1000000000000) }
              assert(y == z);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "nested-div-collapse" $ do
        -- (A/c1)/c2 == A/(c1*c2) for literals c1,c2 (floor identity). With A a
        -- symbolic product the divisions are abstracted, so the lemma is what
        -- collapses chained constant divisions like x*rate/1e9/1e18 to x*rate/1e27.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_nested_div_collapse(uint256 a, uint256 b) external pure {
              uint256 lhs; uint256 rhs;
              assembly { let p := mul(a, b)
                lhs := div(div(p, 1000000000), 1000000000000000000)
                rhs := div(p, 1000000000000000000000000000) }
              assert(lhs == rhs);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "fraction-reduce" $ do
        -- fraction-reduce: (c1*x)/c2 == x/(c2/c1) when c1 | c2 (mirror of
        -- const-cancel, which needs c2 | c1). (x*1e6)/1e18 == x/1e12 — discharges
        -- the precision step that scales DOWN to fewer decimals (convert-to-usdc).
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_fraction_reduce(uint256 x) external pure {
              require(x < (1<<128));
              uint256 y; uint256 z;
              assembly { y := div(mul(x, 1000000), 1000000000000000000)  z := div(x, 1000000000000) }
              assert(y == z);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "fraction-reduce-cex" $ do
        -- soundness guard: the fraction-reduce lemma must not over-prove. A wrong
        -- closed form ((x*1e6)/1e18 == x/1e12 + 1) is false for every x, so it
        -- must NOT come back QED (the lemma pins the LHS to x/1e12, exposing the
        -- off-by-one as a real counterexample rather than a spurious proof).
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_fraction_reduce_wrong(uint256 x) external pure {
              require(x < (1<<128));
              uint256 y; uint256 z;
              assembly { y := div(mul(x, 1000000), 1000000000000000000)  z := add(div(x, 1000000000000), 1) }
              assert(y == z);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Wrong closed form must not be QED" (not (null res))
    , testAbstractArith "ceildiv-cancel" $ do
        -- ceilDiv-cancel: Math.ceilDiv(c1*x, c2) == (c1/c2)*x when c2 | c1 (the
        -- product is always divisible, so round-up equals round-down). The divide is
        -- abstracted over the (c1*x - 1) dividend, so the lemma pins it. Discharges
        -- the round-up multiply-up in previewSwapExactOut (e.g. usds->usdc == x*1e12).
        Just c <- solcRuntime "C" [i|
          contract C {
            function ceilDiv(uint256 a, uint256 b) internal pure returns (uint256) {
              return a == 0 ? 0 : (a - 1) / b + 1;
            }
            function prove_ceildiv_cancel(uint256 x) external pure {
              require(x < (1<<128));
              uint256 y = ceilDiv(x * 1000000000000000000, 1000000);
              uint256 z; unchecked { z = x * 1000000000000; }
              assert(y == z);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "ceildiv-cancel-cex" $ do
        -- soundness guard: a wrong closed form (off by one) must NOT be QED.
        Just c <- solcRuntime "C" [i|
          contract C {
            function ceilDiv(uint256 a, uint256 b) internal pure returns (uint256) {
              return a == 0 ? 0 : (a - 1) / b + 1;
            }
            function prove_ceildiv_cancel_wrong(uint256 x) external pure {
              require(x < (1<<128));
              uint256 y = ceilDiv(x * 1000000000000000000, 1000000);
              uint256 z; unchecked { z = x * 1000000000000 + 1; }
              assert(y == z);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Wrong closed form must not be QED" (not (null res))
    , testAbstractArith "ceildiv-symbolic-divisor" $ do
        -- dividend step: ceilDiv(a, r) is a/r or one more, for a symbolic divisor r,
        -- as in previewSwapExactOut's round-up against a round-down expectation
        Just c <- solcRuntime "C" [i|
          contract C {
            function ceilDiv(uint256 a, uint256 b) internal pure returns (uint256) {
              return a == 0 ? 0 : (a - 1) / b + 1;
            }
            function prove_ceildiv_step(uint256 x, uint256 r) external pure {
              require(x < (1<<128) && r != 0);
              uint256 a = x * 1000000000000000000000000000;
              assert(ceilDiv(a, r) - a / r <= 1);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "ceildiv-symbolic-divisor-cex" $ do
        -- soundness guard: rounding up is not always the same as rounding down
        Just c <- solcRuntime "C" [i|
          contract C {
            function ceilDiv(uint256 a, uint256 b) internal pure returns (uint256) {
              return a == 0 ? 0 : (a - 1) / b + 1;
            }
            function prove_ceildiv_step_wrong(uint256 x, uint256 r) external pure {
              require(x < (1<<128) && r != 0);
              uint256 a = x * 1000000000000000000000000000;
              assert(ceilDiv(a, r) == a / r);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected a counterexample" (any isCex res)
    , testAbstractArith "scaled-product-telescope" $ do
        -- scaled-product telescoping: a*b/c - a*(b-k)/c == a*(k/c) when c | k (here
        -- c == k == 1e27, so the coefficient is a). This is the ONLY lemma that
        -- relates two DISTINCT abstract products (a*b and a*(b-1e27), both
        -- symbolic*symbolic), so it discharges value-change accounting identities
        -- like s*rate/1e27 - s == s*(rate-1e27)/1e27 (the third assertion of an
        -- ERC4626 conversionRate test).
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_telescope(uint256 s, uint256 q) external pure {
              require(s <= 1000000000000000000000000000000);   // 1e30
              require(q >= 1000000000000000000000000000);      // 1e27
              require(q <= 1000000000000000000000000000000);   // 1e30
              assert(s * q / 1000000000000000000000000000 - s
                  == s * (q - 1000000000000000000000000000) / 1000000000000000000000000000);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertEqualM "Must be QED" [] res
    , testAbstractArith "scaled-product-telescope-cex" $ do
        -- A wrong difference (+1) is exposed after exact multiplication refinement.
        Just c <- solcRuntime "C" [i|
          contract C {
            function prove_telescope_wrong(uint256 s, uint256 q) external pure {
              require(s <= 1000000000000000000000000000000);
              require(q >= 1000000000000000000000000000);
              require(q <= 1000000000000000000000000000000);
              assert(s * q / 1000000000000000000000000000 - s
                  == s * (q - 1000000000000000000000000000) / 1000000000000000000000000000 + 1);
            }
          } |]
        (_, res) <- withBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected an off-by-one counterexample" (any isCex res)
    -- natively these all time out
    , provesAbstractly "muldiv-symbolic-denominator-cap" "uint256 a, uint256 n, uint256 d"
        "require(a < (1<<128) && d < (1<<128) && n <= d); uint256 r; assembly { r := div(mul(a, n), d) } assert(r <= a);"
    , provesAbstractly "share-price-falls-as-assets-grow" "uint256 a, uint256 ts, uint256 ta1, uint256 ta2"
        "require(ta1 != 0 && ta1 <= ta2); uint256 s1; uint256 s2; assembly { s1 := div(mul(a, ts), ta1) s2 := div(mul(a, ts), ta2) } assert(s2 <= s1);"
    , provesAbstractly "two-hop-fee-cap" "uint256 a, uint256 f1, uint256 f2, uint256 d"
        "require(a < (1<<128) && d < (1<<128) && f1 <= d && f2 <= d); uint256 x; uint256 y; assembly { x := div(mul(a, f1), d) y := div(mul(x, f2), d) } assert(y <= a);"
    , provesAbstractly "floor-rounding" "uint256 a, uint256 b, uint256 c"
        "uint256 p; uint256 q; uint256 r; assembly { p := mul(a, b) q := div(p, c) r := mul(q, c) } assert(r <= p);"
    , provesAbstractly "roundtrip-virtual-offset" "uint256 a, uint256 ts, uint256 ta"
        "require(a < (1<<127) && ts < (1<<127) && ta < (1<<127)); uint256 s; uint256 o; assembly { s := div(mul(a, add(ts, 1)), add(ta, 1)) o := div(mul(s, add(ta, 1)), add(ts, 1)) } assert(o <= a);"
    -- checked arithmetic: the overflow check is itself a division of the product
    , provesAbstractly "checked-muldiv-cap" "uint256 a, uint256 n, uint256 d"
        "require(a < (1<<128) && d < (1<<128) && n <= d && d != 0); uint256 r = a * n / d; assert(r <= a);"
    , provesAbstractly "checked-mul-div-cancel" "uint256 x, uint256 y"
        "require(y != 0); uint256 r = x * y / y; assert(r == x);"
    , provesAbstractly "muldiv-monotone-literal-divisor" "uint256 a1, uint256 a2, uint256 p"
        "require(a1 <= a2 && a2 < (1<<128) && p < (1<<128)); uint256 r1; uint256 r2; assembly { r1 := div(mul(a1, p), 1000000000000000000) r2 := div(mul(a2, p), 1000000000000000000) } assert(r1 <= r2);"
    -- PSM3's previewSwapExactOut: a ceilDiv by a symbolic rate, scaled up and back, against the round-down
    , provesAbstractly "ceildiv-rate-vs-floor" "uint256 x, uint256 r"
        "require(x <= type(uint128).max && r >= 1e23 && r <= 1e30); uint256 a = x * 1e27; uint256 e = a / r; uint256 u = a == 0 ? 0 : (a - 1) / r + 1; uint256 v = u * 1e18; uint256 w = v == 0 ? 0 : (v - 1) / 1e18 + 1; assert(w - e <= 1);"
    -- PSM3's swap round trip usds -> susds -> usds
    , provesAbstractly "const-div-roundtrip" "uint256 x, uint256 r"
        "require(x <= type(uint128).max && r != 0 && r <= type(uint128).max); uint256 o; uint256 b; assembly { o := div(mul(x, 1000000000000000000000000000), r) b := div(mul(r, o), 1000000000000000000000000000) } assert(b <= x);"
    -- previewSwapExactOut with a concrete rate: the round-up divisor is a multiple of the scale
    , provesAbstractly "ceildiv-fraction-reduce" "uint256 x"
        "require(x <= type(uint128).max); uint256 a = x * 1e27; uint256 e = a / 1e30; uint256 u = a == 0 ? 0 : (a - 1) / 1e30 + 1; uint256 v = u * 1e18; uint256 w = v == 0 ? 0 : (v - 1) / 1e18 + 1; assert(w - e <= 1);"
    -- the same, with x from forge-std's bound(), a remainder
    , provesAbstractly "ceildiv-fraction-reduce-bounded" "uint256 y"
        "uint256 x = 1 + y % 1e30; uint256 a = x * 1e27; uint256 e = a / 1e30; uint256 u = (a - 1) / 1e30 + 1; uint256 v = u * 1e18; uint256 w = (v - 1) / 1e18 + 1; assert(w - e <= 1);"
    , testAbstractArith "ceildiv-fraction-reduce-cex" $ do
        Just c <- abstractArithContract "uint256 x"
          "require(x <= type(uint128).max); uint256 a = x * 1e27; uint256 e = a / 1e30; uint256 u = a == 0 ? 0 : (a - 1) / 1e30 + 1; assert(u == e);"
        (_, res) <- withShortBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
        assertBoolM "Expected a counterexample" (any isCex res)
    , provesAbstractly "divmod-identity" "uint256 a, uint256 b"
        "require(b != 0); uint256 r; assembly { r := add(mul(div(a, b), b), mod(a, b)) } assert(r == a);"
    -- the lemmas would need the cross term x2*w1, which the query never mentions
    , abstractArithGap "gap-monotone-in-both-factors" "uint256 x1, uint256 x2, uint256 w1, uint256 w2"
        "require(x1 <= x2 && w1 <= w2 && x2 < (1<<100) && w2 < (1<<100)); uint256 r1; uint256 r2; assembly { r1 := div(mul(x1, w1), 1000000000000000000) r2 := div(mul(x2, w2), 1000000000000000000) } assert(r1 <= r2);"
    ]
  ]

testAbstractArith :: TestName -> ReaderT Env IO () -> TestTree
testAbstractArith a b = let testEnvAbstract = Env { config = testEnv.config { abstractArith = True } }
  in testCase a $ runEnv testEnvAbstract b

withShortBitwuzlaSolver :: App m => (SolverGroup -> m a) -> m a
withShortBitwuzlaSolver = withSolvers Bitwuzla 3 (Just 5) defMemLimit

-- | The result for these props under abstract arithmetic, and the phase that gave it.
abstractPhase :: [Prop] -> IO (SMTResult, SolvePhase)
abstractPhase ps = runEnv env $ withShortBitwuzlaSolver $ \s -> checkSatWithPropsPhase s Nothing ps
  where env = Env { config = testEnv.config { abstractArith = True, simp = False } }

abstractArithContract :: Text -> Text -> App m => m (Maybe ByteString)
abstractArithContract params body =
  solcRuntime "C" ("contract C { function prove(" <> params <> ") external pure { " <> body <> " } }")

-- | A function body whose assertions must verify with abstract arithmetic.
provesAbstractly :: TestName -> Text -> Text -> TestTree
provesAbstractly name params body = testAbstractArith name $ do
  Just c <- abstractArithContract params body
  (_, res) <- withShortBitwuzlaSolver $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
  assertEqualM "Must be QED" [] res

-- | A true property that neither the lemmas nor the solver decide yet. When
-- one of these starts verifying, move it to 'provesAbstractly'.
abstractArithGap :: TestName -> Text -> Text -> TestTree
abstractArithGap name params body = testAbstractArith name $ do
  Just c <- abstractArithContract params body
  (_, res) <- withSolvers Bitwuzla 1 (Just 1) defMemLimit $ \s -> checkAssert s defaultPanicCodes c Nothing [] defaultVeriOpts
  assertBoolM "a true property must not be falsified" (not (any isCex res))
  assertBoolM "expected no proof yet" (not (null res))

-- | The cases of the "Arith" group without abstract arithmetic
arithmeticTests :: TestTree
arithmeticTests = testGroup "Arithmetic tests" (arithGroups False)

arithGroups :: Bool -> [TestTree]
arithGroups abstract =
  map (runArithCase abstract) arithCases ++
  [ testGroup "Tests for signed division and modulo" (map (runArithCase abstract) signedDivModCases)
  , testGroup "ABDK math tests" (map (runArithCase abstract) abdkMathCases)
  ]

data ArithCase = ArithCase
  { acName :: TestName
  , acSig :: Maybe Sig
  , acProved :: Bool
  , acTimeout :: Maybe Natural
  , acSlowNatively :: Bool
  , acSrc :: Text
  }

proves, refutes :: TestName -> Text -> ArithCase
proves n = ArithCase n Nothing True (Just 5) False
refutes n = ArithCase n Nothing False (Just 5) False

runArithCase :: Bool -> ArithCase -> TestTree
runArithCase abstract ac = skip $ testCase ac.acName $ runEnv env $ do
  Just c <- solcRuntime "C" ac.acSrc
  (_, res) <- withSolvers Bitwuzla 3 ac.acTimeout defMemLimit $ \s -> checkAssert s defaultPanicCodes c ac.acSig [] defaultVeriOpts
  liftIO $ case (ac.acProved, res) of
    (True, _) -> assertEqual "Must be QED" [] res
    (False, _) | abstract -> assertBool "Expected counterexample" (any isCex res)
    (False, [Cex _]) -> pure ()
    (False, _) -> assertFailure "There should be exactly one cex"
  where
    env = Env { config = testEnv.config { abstractArith = abstract } }
    skip = if ac.acSlowNatively && not abstract then ignoreTestBecause "Currently takes too long" else id

-- Adapted from halmos (tests/regression/test/Arith.t.sol, tests/solver/test/SignedDiv.t.sol, tests/solver/test/Math.t.sol)
arithCases :: [ArithCase]
arithCases =
  [ (proves "math-avg" [i|
      contract C {
        function prove_Avg(uint a, uint b) external pure {
          require(a + b >= a);
          unchecked {
            uint r1 = (a & b) + (a ^ b) / 2;
            uint r2 = (a + b) / 2;
            assert(r1 == r2);
          }
        }
      } |]) { acTimeout = Nothing }
  , proves "unsigned-div-by-zero" [i|
      contract C {
        function prove_unsigned_div_by_zero(uint256 a) external pure {
          uint256 result;
          assembly { result := div(a, 0) }
          assert(result == 0);
        }
      } |]
  , (proves "arith-div-pass" [i|
      contract C {
        function prove_Div_pass(uint x, uint y) external pure {
          require(x > y);
          require(y > 0);
          uint q;
          assembly { q := div(x, y) }
          assert(q != 0);
        }
      } |]) { acTimeout = Nothing }
  , (refutes "arith-div-fail" [i|
      contract C {
        function prove_Div_fail(uint x, uint y) external pure {
          require(x > y);
          uint q;
          assembly { q := div(x, y) }
          assert(q != 0);
        }
      } |]) { acTimeout = Nothing }
  , (refutes "arith-mod-fail" [i|
      contract C {
        function prove_Mod_fail(uint x, uint y) external pure {
          require(x > y);
          uint q;
          assembly { q := mod(x, y) }
          assert(q != 0);
        }
      } |]) { acTimeout = Nothing }
  , (proves "arith-mod" [i|
      contract C {
        function unchecked_smod(int x, int y) internal pure returns (int ret) {
          assembly { ret := smod(x, y) }
        }
        function prove_Mod(int x, int y) external pure {
          unchecked {
            assert(unchecked_smod(x, 0) == 0);
            assert(x % 1 == 0);
            assert(x % 2 < 2 && x % 2 > -2);
            assert(x % 4 < 4 && x % 4 > -4);
            int x_smod_y = unchecked_smod(x, y);
            assert(x_smod_y <= y || y < 0);}
        }
      } |]) { acTimeout = Nothing }
  , (refutes "math-mint-fail" [i|
      contract C {
        function prove_mint(uint s, uint A1, uint S1) external pure {
          uint a = (s * A1) / S1;
          uint A2 = A1 + a;
          uint S2 = S1 + s;
          assert(A1 * S2 <= A2 * S1);
        }
      } |]) { acTimeout = Nothing, acSlowNatively = True }
  ]

signedDivModCases :: [ArithCase]
signedDivModCases =
  [ proves "sdiv-by-one" [i|
      contract C {
        function prove_sdiv_by_one(int256 a) external pure {
          int256 result;
          assembly { result := sdiv(a, 1) }
          assert(result == a);
        }
      } |]
  , proves "sdiv-by-neg-one" [i|
      contract C {
        function prove_sdiv_by_neg_one(int256 a) external pure {
          int256 result;
          assembly { result := sdiv(a, sub(0, 1)) }
          if (a == -170141183460469231731687303715884105728 * 2**128) { // type(int256).min
              assert(result == a);
          } else {
              assert(result == -a);
          }
        }
      } |]
  , proves "sdiv-intmin-by-two" [i|
      contract C {
        function prove_sdiv_intmin_by_two() external pure {
          int256 result;
          assembly {
            let intmin := 0x8000000000000000000000000000000000000000000000000000000000000000
            result := sdiv(intmin, 2)
          }
          // -2**254 is 0xc000...0000
          assert(result == -0x4000000000000000000000000000000000000000000000000000000000000000);
        }
      } |]
  , proves "smod-by-zero" [i|
      contract C {
        function prove_smod_by_zero(int256 a) external pure {
          int256 result;
          assembly { result := smod(a, 0) }
          assert(result == 0);
        }
      } |]
  , proves "smod-intmin-by-three" [i|
      contract C {
        function prove_smod_intmin_by_three() external pure {
          int256 result;
          assembly { result := smod(0x8000000000000000000000000000000000000000000000000000000000000000, 3) }
          assert(result == -2);
        }
      } |]
  , proves "sdiv-by-zero" [i|
      contract C {
        function prove_sdiv_by_zero(int256 a) external pure {
          int256 result;
          assembly { result := sdiv(a, 0) }
          assert(result == 0);
        }
      } |]
  , proves "sdiv-zero-dividend" [i|
      contract C {
        function prove_sdiv_zero_dividend(int256 b) external pure {
          int256 result;
          assembly { result := sdiv(0, b) }
          assert(result == 0);
        }
      } |]
  , proves "sdiv-truncation" [i|
      contract C {
        function prove_sdiv_truncation() external pure {
          int256 result;
          assembly { result := sdiv(sub(0, 7), 2) }
          assert(result == -3);
        }
      } |]
  , (proves "sdiv-sign-symmetry" [i|
      contract C {
        function prove_sdiv_sign_symmetry(int256 a, int256 b) external pure {
          if (a == -57896044618658097711785492504343953926634992332820282019728792003956564819968) return;
          if (b == -57896044618658097711785492504343953926634992332820282019728792003956564819968) return;
          if (b == 0) return;
          int256 r1;
          int256 r2;
          assembly {
            r1 := sdiv(a, b)
            r2 := sdiv(sub(0, a), sub(0, b))
          }
          assert(r1 == r2);
        }
      } |]) { acTimeout = Nothing, acSlowNatively = True }
  , (proves "sdiv-sign-antisymmetry" [i|
      contract C {
        function prove_sdiv_sign_antisymmetry(int256 a, int256 b) external pure {
          if (a == -57896044618658097711785492504343953926634992332820282019728792003956564819968) return;
          if (b == 0) return;
          int256 r1;
          int256 r2;
          assembly {
            r1 := sdiv(a, b)
            r2 := sdiv(sub(0, a), b)
          }
          assert(r1 == -r2);
        }
      } |]) { acSlowNatively = True }
  , proves "smod-by-one" [i|
      contract C {
        function prove_smod_by_one(int256 a) external pure {
          int256 r1;
          int256 r2;
          assembly {
            r1 := smod(a, 1)
            r2 := smod(a, sub(0, 1))
          }
          assert(r1 == 0);
          assert(r2 == 0);
        }
      } |]
  , proves "smod-zero-dividend" [i|
      contract C {
        function prove_smod_zero_dividend(int256 b) external pure {
          int256 result;
          assembly { result := smod(0, b) }
          assert(result == 0);
        }
      } |]
  , proves "smod-sign-matches-dividend" [i|
      contract C {
        function prove_smod_sign_matches_dividend(int256 a, int256 b) external pure {
          if (b == 0 || a == 0) return;
          int256 result;
          assembly { result := smod(a, b) }
          if (result != 0) {
            assert((a > 0 && result > 0) || (a < 0 && result < 0));
          }
        }
      } |]
  , proves "smod-intmin" [i|
      contract C {
        function prove_smod_intmin() external pure {
          int256 result;
          assembly { result := smod(0x8000000000000000000000000000000000000000000000000000000000000000, 2) }
          assert(result == 0);
        }
      } |]
  , proves "sdiv-intmin-by-neg-one" [i|
      contract C {
        function prove_sdiv_intmin_by_neg_one() external pure {
          int256 result;
          assembly {
            let intmin := 0x8000000000000000000000000000000000000000000000000000000000000000
            result := sdiv(intmin, sub(0, 1))
          }
          // EVM defines sdiv(MIN_INT, -1) = MIN_INT (overflow)
          assert(result == -57896044618658097711785492504343953926634992332820282019728792003956564819968);
        }
      } |]
  , proves "smod-intmin-by-neg-one" [i|
      contract C {
        function prove_smod_intmin_by_neg_one() external pure {
          int256 result;
          assembly {
            let intmin := 0x8000000000000000000000000000000000000000000000000000000000000000
            result := smod(intmin, sub(0, 1))
          }
          // smod(MIN_INT, -1) = 0 since MIN_INT is divisible by -1
          assert(result == 0);
        }
      } |]
  , proves "sdiv-intmin-by-intmin" [i|
      contract C {
        function prove_sdiv_intmin_by_intmin() external pure {
          int256 result;
          assembly {
            let intmin := 0x8000000000000000000000000000000000000000000000000000000000000000
            result := sdiv(intmin, intmin)
          }
          assert(result == 1);
        }
      } |]
  ]

abdkMathCases :: [ArithCase]
abdkMathCases =
  -- "make verify-hevm T=<function>" in https://github.com/gustavo-grieco/abdk-math-64.64-verification
  [ (proves "prove_div_values-abdk" [i|
      contract C {
          bool public IS_TEST = true;

          int128 private constant MIN_64x64 = -0x80000000000000000000000000000000;
          int128 private constant MAX_64x64 = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF;

          // ABDKMath64x64.fromInt(0) == 0
          int128 private constant ZERO_FP = 0;
          // ABDKMath64x64.fromInt(1) == 1 << 64
          int128 private constant ONE_FP = 0x10000000000000000;

          // ABDKMath64x64.div
          function div(int128 x, int128 y) internal pure returns (int128) {
              unchecked {
                  require(y != 0);
                  int256 result = (int256(x) << 64) / y;
                  require(result >= MIN_64x64 && result <= MAX_64x64);
                  return int128(result);
              }
          }

          // ABDKMath64x64.abs
          function abs(int128 x) internal pure returns (int128) {
              unchecked {
                  require(x != MIN_64x64);
                  return x < 0 ? -x : x;
              }
          }

          // Property: |x / y| <= |x| when |y| >= 1, and |x / y| >= |x| when |y| < 1
          function prove_div_values(int128 x, int128 y) public pure {
              require(y != ZERO_FP);

              int128 x_y = abs(div(x, y));

              if (abs(y) >= ONE_FP) {
                  assert(x_y <= abs(x));
              } else {
                  assert(x_y >= abs(x));
              }
          }
      } |]) { acSig = Just $ Sig "prove_div_values(int128,int128)" [AbiIntType 128, AbiIntType 128], acSlowNatively = True }
  , (proves "prove_div_negative_divisor" [i|
      contract C {
          bool public IS_TEST = true;

          int128 private constant MIN_64x64 = -0x80000000000000000000000000000000;
          int128 private constant MAX_64x64 = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF;

          // ABDKMath64x64.fromInt(0) == 0
          int128 private constant ZERO_FP = 0;

          // ABDKMath64x64.div
          function div(int128 x, int128 y) internal pure returns (int128) {
              unchecked {
                  require(y != 0);
                  int256 result = (int256(x) << 64) / y;
                  require(result >= MIN_64x64 && result <= MAX_64x64);
                  return int128(result);
              }
          }

          // ABDKMath64x64.neg
          function neg(int128 x) internal pure returns (int128) {
              unchecked {
                  require(x != MIN_64x64);
                  return -x;
              }
          }

          // Property: x / (-y) == -(x / y)
          function prove_div_negative_divisor(int128 x, int128 y) public pure {
              require(y < ZERO_FP);

              int128 x_y = div(x, y);
              int128 x_minus_y = div(x, neg(y));

              assert(x_y == neg(x_minus_y));
          }
      } |]) { acSig = Just $ Sig "prove_div_negative_divisor(int128,int128)" [AbiIntType 128, AbiIntType 128], acSlowNatively = True }
  ]

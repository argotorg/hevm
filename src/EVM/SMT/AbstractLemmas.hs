{- |
   Module: EVM.SMT.AbstractLemmas
   Description: The catalogue of sound algebraic lemmas for abstract arithmetic.

   Multiplication starts uninterpreted, so the solver does not bit-blast a
   symbolic product during the proof phase; we add only /sound/ algebraic facts
   about @abst_evm_bvmul@/@abst_evm_bvudiv@. Each lemma is a 'LemmaInst'
   constructor, a 'collectLemmas' clause (its trigger) and an 'emitLemma'
   clause (its premises and conclusions + why it is sound); GHC's exhaustiveness checker
   ties the three together. To audit soundness, read 'emitLemma': every
   emitted assertion is true of ordinary arithmetic, so anything derived from
   them holds for the real operations too.
-}
module EVM.SMT.AbstractLemmas
  ( LemmaInst(..)
  , collectLemmas
  , lemmaFamily
  , lemmaDivs
  , lemmaMuls
  , emitLemma
  , Clause(..)
  , Premise(..)
  , premiseProp
  , clauseLabel
  , renderClause
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (sort, tails)
import Data.Text.Lazy.Builder (Builder)

import EVM.SMT.AbstractBase
import EVM.SMT.SMTLIB (sp, zero, one, wordAsBV)
import EVM.SMT.Types (SMTEntry(..))
import EVM.Types (EType(EWord), Err, W256, Expr, Expr(Lit), Prop(..))
import EVM.Types qualified as T

-- | A single firing of a lemma family, carrying the sub-terms it matched.
data LemmaInst
  = Comm          (Expr EWord) (Expr EWord)                            -- ^ a*b = b*a
  | Identity      (Expr EWord) (Expr EWord)                            -- ^ x*0, 0*y, x*1, 1*y
  | DivMulLink    (Expr EWord) (Expr EWord)                            -- ^ (a/b)*b <= a
  | MulMono       (Expr EWord) (Expr EWord) (Expr EWord)               -- ^ x<=y => x*z<=y*z
  | DivMono       (Expr EWord) (Expr EWord) (Expr EWord)               -- ^ x<=y => x/z<=y/z
  | DivisorMono   (Expr EWord) (Expr EWord) (Expr EWord)               -- ^ y1<=y2 => x/y2<=x/y1
  | MulDivBound   (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)  -- ^ (x*y)/z <= x or y
  | MulDivExact   (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)  -- ^ (x*y)/y == x (own-factor divisor)
  | DivModEuclid  (Expr EWord) (Expr EWord)                            -- ^ (a/b)*b + a%b == a
  | MulModCollapse (Expr EWord) (Expr EWord) (Expr EWord)              -- ^ mulmod(a,b,c) bounds and collapse
  | DivMulModCollapse (Expr EWord) (Expr EWord) (Expr EWord) [(Expr EWord, Expr EWord)]
  | DivBound      (Expr EWord) (Expr EWord)
  | ProductBound  (Expr EWord) (Expr EWord)
  | SignedProduct (Expr EWord) (Expr EWord)
  | SignedMulMono W256 (Expr EWord) (Expr EWord)
  | ProductSize W256 (Expr EWord) (Expr EWord)
  | ProductSum (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | IntegerRoot W256 (Expr EWord) (Expr EWord) (Expr EWord)
  | SquareOrder (Expr EWord) (Expr EWord) (Expr EWord)
  | ShiftedSquare (Expr EWord) (Expr EWord) (Expr EWord)
  | NegatedProduct (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | QuotientSize (Expr EWord) (Expr EWord)
  | QuotientPivot (Expr EWord) (Expr EWord) (Expr EWord)
  | CrossMultiply W256 (Expr EWord) (Expr EWord) W256 (Expr EWord)
  | SplitDivisor W256 (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | Overlap Estimate Estimate
  | SignedDivMul (Expr EWord) (Expr EWord) (Expr EWord)
  | RoundTrip     (Expr EWord) (Expr EWord) (Expr EWord) [(Expr EWord, Expr EWord)] -- ^ guarded ((x*A)/B * B)/A <= x
  | ConstMulMono  W256 (Expr EWord) (Expr EWord)                       -- ^ x<=y => c*x<=c*y
  | ConstCancel   (Expr EWord) W256 W256 (Expr EWord)                  -- ^ (c1*x)/c2 == (c1/c2)*x
  | NestedDiv     (Expr EWord) W256 W256                               -- ^ (A/c1)/c2 == A/(c1*c2)
  | FracReduce    (Expr EWord) W256 W256 (Expr EWord)                  -- ^ (c1*x)/c2 == x/(c2/c1)
  | CeilDivCancel (Expr EWord) W256 W256 (Expr EWord)                  -- ^ ceilDiv(c1*x,c2) inner divide
  | Telescope     (Expr EWord) (Expr EWord) W256 W256                  -- ^ (a*b)/c - (a*(b-k))/c == a*(k/c)
  | DivStep       (Expr EWord) W256 (Expr EWord)                       -- ^ (x-k)/z <= x/z <= (x-k)/z + k
  | RemCancel     (Expr EWord) W256 W256 (Expr EWord)                  -- ^ (r + c*q)/c == q for r < c
  | ConstDivBound (Expr EWord) W256 (Expr EWord)                       -- ^ a<=c*x => a/c<=x, c*x<=a => x<=a/c
  | CeilFracReduce (Expr EWord) W256 W256 (Expr EWord)                 -- ^ (c1*x-1)/c2 <= x/(c2/c1) <= it + 1
  | RemBound      (Expr EWord) (Expr EWord)                            -- ^ a%b <= a, a%b < b
  deriving (Eq, Ord)

-- | The family an instance belongs to, for reporting which lemmas fired.
lemmaFamily :: LemmaInst -> String
lemmaFamily = \case
  Comm{} -> "commutativity"
  Identity{} -> "zero/one identity"
  DivMulLink{} -> "div-mul link"
  MulMono{} -> "mul monotonicity"
  DivMono{} -> "dividend monotonicity"
  DivisorMono{} -> "divisor monotonicity"
  MulDivBound{} -> "mulDiv bound"
  MulDivExact{} -> "mulDiv cancellation"
  DivModEuclid{} -> "div-mod identity"
  MulModCollapse{} -> "mulmod collapse"
  DivMulModCollapse{} -> "quotient mulmod collapse"
  DivBound{} -> "quotient bound"
  ProductBound{} -> "product bound"
  SignedProduct{} -> "signed product"
  SignedMulMono{} -> "signed multiplication monotonicity"
  ProductSize{} -> "product magnitude"
  ProductSum{} -> "multiply a sum"
  IntegerRoot{} -> "integer square root"
  SquareOrder{} -> "product monotonicity"
  ShiftedSquare{} -> "shifted square"
  NegatedProduct{} -> "negated product"
  QuotientSize{} -> "quotient sign and size"
  QuotientPivot{} -> "compare a quotient with a candidate"
  CrossMultiply{} -> "cross multiplication"
  SplitDivisor{} -> "division by a product"
  Overlap{} -> "rounding intervals"
  SignedDivMul{} -> "signed division remainder"
  RoundTrip{} -> "round-trip bound"
  ConstMulMono{} -> "const-mul monotonicity"
  ConstCancel{} -> "const cancellation"
  NestedDiv{} -> "nested-division collapse"
  FracReduce{} -> "fraction reduction"
  CeilDivCancel{} -> "ceilDiv cancellation"
  Telescope{} -> "telescope"
  DivStep{} -> "dividend step"
  RemCancel{} -> "remainder cancellation"
  ConstDivBound{} -> "const-div bound"
  CeilFracReduce{} -> "ceilDiv fraction reduction"
  RemBound{} -> "remainder bound"

-- | Divisions an instance's assertion mentions that are neither in the goal
-- nor in the saturated set.
lemmaDivs :: LemmaInst -> [(Expr EWord, Expr EWord)]
lemmaDivs = \case
  Overlap x y -> [ (a, b) | e <- [x, y], T.Add _ (T.Div a b) <- [e.above] ]
  SplitDivisor n d a _ _ -> [(mag (T.SDiv (Lit n) d), a)]
  FracReduce _ c1 c2 x -> [(x, Lit (c2 `div` c1))]
  CeilFracReduce _ c1 c2 x -> [(x, Lit (c2 `div` c1))]
  _ -> []

-- | Products introduced by lemmas for the ground-truth check.
lemmaMuls :: LemmaInst -> [(Expr EWord, Expr EWord)]
lemmaMuls = \case
  IntegerRoot _ _ _ r -> [(r, r)]
  QuotientPivot _ b d -> [magnitudes b d]
  CrossMultiply _ x _ _ d -> [magnitudes x d]
  _ -> []

-- | Every lemma instance triggered by the saturated term set, in emission
-- order. One clause per family; see 'emitLemma' for the math.
collectLemmas :: AbstractCtx -> [LemmaInst]
collectLemmas ctx =
     -- commutativity + 0/1 identities over every product
     [ Comm a b            | (a, b) <- ctx.acMuls ]
  <> [ Identity a b        | (a, b) <- ctx.acMuls ]
     -- the div<->mul link, one per division
  <> [ DivMulLink a b      | (a, b) <- ctx.acUDivs ]
     -- monotonicities over shared-operand pairs
  <> [ MulMono x y z       | (x, y, z) <- sharedPairs products ]
  <> [ DivMono x y z       | (x, y, z) <- sharedPairs (ctx.acUDivs) ]
  <> [ DivisorMono y1 y2 x | (y1, y2, x) <- divisorPairs independentDivs ]
     -- product-over-divisor bound, for divisions whose dividend is a product
  <> [ MulDivBound a x y b | (a, b) <- ctx.acUDivs, Just (x, y) <- [asMul a] ]
     -- exact cancellation when the divisor is one of the product's own factors
  <> [ MulDivExact a x y b | (a, b) <- ctx.acUDivs, Just (x, y) <- [asMul a], y == b || x == b ]
     -- link matching quotient and remainder terms
  <> [ DivModEuclid a b | (a, b) <- ctx.acUDivs, (a', b') <- ctx.acUMods, a == a', b == b' ]
     -- mulmod bounds and collapse, one per mulmod term
  <> [ MulModCollapse a b c | (a, b, c) <- ctx.acMulMods ]
  <> [ DivBound a b | (a, b) <- ctx.acUDivs ]
  <> [ ProductBound a b | (a, b) <- ctx.acMuls ]
  <> [ SignedProduct x y | (x, y) <- signedProducts ]
  <> [ SignedMulMono c x y
     | (x, y) <- bothOrders signedProducts, (v, c) <- ctx.acSignedBounds
     , x == v, c /= 0, c < 2 ^ (127 :: Int) ]
  <> [ ProductSize n x y | (n, x, y) <- ctx.acScaledMuls ]
  <> [ ProductSum x v y z
     | (x, v) <- products, T.Add y z <- [uncast v]
     , (x, y) `elem` products, (x, z) `elem` products ]
  <> [ IntegerRoot bound p seed r | (p, r, seed, bound) <- roots ]
  <> [ SquareOrder x y s | (x, y) <- signedProducts, s <- squares
     , (T.Mul x y, s) `elem` rootTerms || (s, s) `elem` ctx.acMuls ]
  <> [ ShiftedSquare x z shift
     | x <- squares, (z, z') <- ctx.acMuls, z == z', x /= z
     , shift <- case z of
         T.SHL (Lit k) _ -> [Lit k]
         T.ITE{} -> [T.Sub (T.CLZ x) (T.CLZ z)]
         _ -> [] ]
  <> [ ConstMulMono c (Lit c) x | (c, x) <- ctx.acConstMuls, signed128 x, c < 2 ^ (128 :: Int) ]
  <> [ NegatedProduct a b x y
     | (a, b) <- ctx.acMuls, let x = unnegate a, let y = unnegate b
     , a /= x || b /= y, (x, y) `elem` products ]
  <> [ QuotientSize a b | (a, b) <- ctx.acSDivs, not (null pivots) ]
  <> [ QuotientPivot a b d | (a, b) <- ctx.acSDivs, d <- divisors, b /= d
     , b `elem` pivots || d `elem` pivots ]
  <> [ CrossMultiply n x b c d
     | (T.SHL (Lit n) x, b) <- ctx.acSDivs, signed128 x, signed128 b, n <= 127
     , (Lit c, d) <- ctx.acSDivs, c > 0, c `mod` (2 ^ n) == 0
     , c `div` (2 ^ n) < 2 ^ (128 :: Int) ]
  <> [ SplitDivisor n d a b p
     | (Lit n, p) <- ctx.acUDivs, (a, b) <- mulPairs p, (Lit m, d) <- ctx.acSDivs
     , n == m, n < 2 ^ (255 :: Int), b == d || b == T.Sub (Lit 0) d || b == mag d ]
  <> [ Overlap a b | a : rest <- tails estimates, b <- rest, a.ideal == b.ideal ]
  <> [ SignedDivMul a b v | (b, v) <- products, T.SDiv a d <- [uncast v], b == d ]
  <> nubOrd [ DivMulModCollapse a b x guards
            | (a, b, Lit m) <- ctx.acMulMods, m == maxBound
            , (q, f) <- [(a, b), (b, a)]
            , Just (x, y, subGuards) <- [quotient q]
            , Just factorGuards <- [factorBound f y]
            , let guards = subGuards <> factorGuards ]
     -- direct cross-divisor round trips matched on the nested shape
  <> [ RoundTrip outerNum aA x guards | (outerNum, aA, x, guards) <- roundTrips ]
     -- const-mul monotonicity over const-products sharing the same constant
  <> [ ConstMulMono c x y  | (c, x) <- ctx.acConstMuls, (c', y) <- ctx.acConstMuls, c == c', x /= y ]
     -- constant cancellation / fraction reduction over constant divisions
  <> [ ConstCancel a c1 c2 x
     | (a, b) <- ctx.acUDivs, Just (c1, x) <- [asConstMul a]
     , Lit c2 <- [b], c2 /= 0, c1 `mod` c2 == 0 ]
  <> [ NestedDiv innerA c1 c2
     | (a, b) <- ctx.acUDivs, Lit c2 <- [b]
     , T.Div innerA (Lit c1) <- [a]
     , c1 /= 0, c2 /= 0, toInteger c1 * toInteger c2 < 2 ^ (256 :: Int) ]
  <> [ FracReduce a c1 c2 x
     | (a, b) <- ctx.acUDivs, Just (c1, x) <- [asConstMul a]
     , Lit c2 <- [b], c2 /= 0, c1 /= 0, c2 `mod` c1 == 0, c2 /= c1 ]
  <> [ CeilDivCancel a c1 c2 x
     | (a, b) <- ctx.acUDivs, Just inner <- [minusOne a]
     , Just (c1, x) <- [asConstMul inner]
     , Lit c2 <- [b], c2 /= 0, c1 `mod` c2 == 0 ]
  <> [ CeilFracReduce a c1 c2 x
     | (a, b) <- ctx.acUDivs, Just inner <- [minusOne a]
     , Just (c1, x) <- [asConstMul inner]
     , Lit c2 <- [b], c2 /= 0, c2 `mod` c1 == 0, c2 /= c1 ]
     -- a division by c next to a product by the same c
  <> [ RemBound a b | (a, b) <- ctx.acUMods ]
  <> nubOrd [ ConstDivBound a c x | (a, Lit c) <- ctx.acUDivs, (c', x) <- ctx.acConstMuls, c == c' ]
     -- scaled-product telescoping (the only cross-product lemma)
  <> [ Telescope a b k c | (a, b, k, c) <- telescopes ]
     -- dividends a literal apart over one divisor, as ceilDiv's (a - 1)/b next to a/b
  <> nubOrd [ DivStep x k z | (T.Sub x (Lit k), z) <- ctx.acUDivs, k /= 0, (x, z) `elem` ctx.acUDivs ]
     -- a multiple of the divisor plus less than it, as a ceilDiv(c*q, c) after simplification
  <> [ RemCancel a r c q
     | (a@(T.Add (Lit r) m), Lit c) <- ctx.acUDivs, Just (c', q) <- [asConstMul m]
     , c == c', r < c ]
  where
    -- Skip quadratic divisor comparisons for a Newton radicand.
    -- Refinement still checks every division.
    independentDivs = filter (\(p, _) -> p `notElem` radicands) ctx.acUDivs
    radicands = [ p | (p, _, _, _) <- roots ]
    roots = [ (p, r, seed, bound)
            | (r, p, lastStep) <- ctx.acDivMinima
            , let (steps, seed) = iterations p 0 lastStep
            , steps > 0
            , let limit = (3 ^ (2 ^ steps :: Int) - 1) `div` 4 :: Integer
                  bound = fromInteger (min (2 ^ (254 :: Int)) (limit * limit - 1)) ]
    iterations :: Expr EWord -> Int -> Expr EWord -> (Int, Expr EWord)
    iterations p n (T.SHR (Lit 1) (T.Add a b))
      | n < 7, a == T.Div p b = iterations p (n + 1) b
      | n < 7, b == T.Div p a = iterations p (n + 1) a
    iterations _ n r = (n, r)
    estimates = roundingEstimates ctx roots
    -- Limit pairwise comparisons to queries with a quotient as a divisor.
    divisors = nubOrd (map snd ctx.acSDivs)
    pivots = [ d | d <- divisors, v <- case d of T.Add a b -> [a, b]; _ -> [d]
                 , T.SDiv{} <- [uncast v] ]
    products = bothOrders ctx.acMuls
    signedProducts = [ (x, y) | (x, y) <- ctx.acMuls, signed128 x, signed128 y ]
    rootTerms = [ (p, r) | (p, r, _, _) <- roots ]
    squares = nubOrd ([x | (x, y) <- ctx.acMuls, x == y] <> [r | (_, r, _, _) <- roots])
    unnegate v = case uncast v of
      T.Sub (Lit 0) x -> x
      _ -> v
    quotient :: Expr EWord -> Maybe (Expr EWord, Expr EWord, [(Expr EWord, Expr EWord)])
    quotient = \case
      T.Div x y -> Just (x, y, [])
      T.Sub d@(T.Div x y) h -> Just (x, y, [(h, d)])
      _ -> Nothing
    -- Limit matches to the divisor itself or a factor bounded by a fixed scale.
    factorBound :: Expr EWord -> Expr EWord -> Maybe [(Expr EWord, Expr EWord)]
    factorBound f y | f == y = Just []
    factorBound f y@Lit{} = Just [(f, y)]
    factorBound _ _ = Nothing
    telescopes = nubOrd
      [ (a, b, k, c)
      | (sd, Lit c) <- ctx.acUDivs, c /= 0
      , Just (f1, f2) <- [asMul sd]
      , (a, T.Sub b (Lit k)) <- [(f1, f2), (f2, f1)]
      , k /= 0, k `mod` c == 0
      , any (`elem` ctx.acUDivs) [ (T.Mul a b, Lit c), (T.Mul b a, Lit c) ] ]
    -- Conditional matches require the expression to equal the matched branch.
    roundTrips = nubOrd
      [ (outerNum, aA, x, [(q0, q) | q0 /= q] <> [(innerNum0, innerNum) | innerNum0 /= innerNum])
      | (outerNum, aA) <- ctx.acUDivs
      , (q0, bB) <- mulPairs outerNum
      , q <- unIte q0
      , T.Div innerNum0 bB' <- [q], bB == bB'
      , innerNum <- unIte innerNum0
      , (x, aA') <- mulPairs innerNum, aA == aA' ]

-- | One assertion of a lemma instance: @premises => conclusion@. The premises
-- are data, so the test suite can evaluate them at a concrete point and count
-- which clauses were actually exercised rather than merely emitted.
data Clause = Clause
  { name       :: String
  , premises   :: [Premise]
  , conclusion :: Builder
  }

data Premise
  = Le    (Expr EWord) (Expr EWord)
  | Equal (Expr EWord) (Expr EWord)
  | Differ (Expr EWord) (Expr EWord)
  deriving (Eq, Ord)

premiseProp :: Premise -> Prop
premiseProp = \case
  Le a b -> PLEq a b
  Equal a b -> PEq a b
  Differ a b -> PNeg (PEq a b)

-- | The family, and the clause when the lemma has several.
clauseLabel :: LemmaInst -> Clause -> String
clauseLabel inst c = lemmaFamily inst <> (if null c.name then "" else ": " <> c.name)

renderClause :: Enc -> Clause -> Err SMTEntry
renderClause enc c = do
  ps <- mapM premise c.premises
  pure $ SMTCommand $ "(assert" `sp` guarded ps <> ")"
  where
    guarded [] = c.conclusion
    guarded [p] = "(=>" `sp` p `sp` c.conclusion <> ")"
    guarded ps = "(=> (and" <> foldMap (" " <>) ps <> ")" `sp` c.conclusion <> ")"
    premise = \case
      Le a b -> rel "bvule" a b
      Equal a b -> rel "=" a b
      Differ a b -> rel "distinct" a b
    rel op a b = do
      ae <- enc a; be <- enc b
      pure $ "(" <> op `sp` ae `sp` be <> ")"

fitsU128 :: Expr EWord -> Premise
fitsU128 x = Le x (Lit (2 ^ (128 :: Int) - 1))

-- | A /sufficient/ condition for x*y not to overflow 256 bits: both operands
-- fit in 128 bits. Deliberately cheaper than the exact predicate
-- @extract 511 256 (bvmul (zext x) (zext y)) = 0@, which forces a 512-bit
-- multiply per lemma instance and times out on large operands. SOUND: when the
-- guard holds there is genuinely no overflow; the cost is completeness for
-- operands above 2^128 (callers bound operands, e.g. @require(x < 2**128)@).
noOverflow :: Expr EWord -> Expr EWord -> [Premise]
noOverflow x y = [fitsU128 x, fitsU128 y]

nonZero :: Expr EWord -> Premise
nonZero x = Differ x (Lit 0)

atMost :: W256 -> Expr EWord -> Premise
atMost bound x = Le x (Lit bound)

atLeast :: W256 -> Expr EWord -> Premise
atLeast k x = Le (Lit k) x

-- Canonical order lets two comparisons share the same abstract product.
magnitudes :: Expr EWord -> Expr EWord -> (Expr EWord, Expr EWord)
magnitudes a b = (mag (min a b), mag (max a b))

mag :: Expr EWord -> Expr EWord
mag x = T.ITE (T.SLT x (Lit 0)) (T.Sub (Lit 0) x) x

newtonStart :: Expr EWord -> Expr EWord
newtonStart p = T.SHL (T.SHR (Lit 1) (T.Sub (Lit 255) (T.CLZ p))) (Lit 1)

rootGuards :: W256 -> Expr EWord -> Expr EWord -> [Premise]
rootGuards bound p seed = [nonZero p, atMost bound p, Equal seed (newtonStart p)]

-- Model each operation independently. The multiset of factors and the
-- positive coefficient (squared to accommodate square-root scales) identify
-- its exact real value. Keep distinct scales and different casts separate.
data Factor = Direct (Expr EWord) | Inverse (Expr EWord) | Radical (Expr EWord)
  deriving (Eq, Ord)

-- The signed result is in [reference - below, reference + above].
-- Use truncation for a ratio of constants to a product of factors and
-- floor otherwise. The choice depends only on the ideal value's key.
data Estimate = Estimate
  { ideal :: (Rational, [Factor])
  , approximation :: Expr EWord
  , below :: Expr EWord
  , above :: Expr EWord
  , conditions :: [Premise]
  }
  deriving (Eq, Ord)

roundingEstimates :: AbstractCtx -> [(Expr EWord, Expr EWord, Expr EWord, W256)] -> [Estimate]
roundingEstimates ctx roots = quotients <> products <> radicals
  where
    scale :: W256 -> Rational
    scale n = 2 ^ n
    square c = c * c
    -- For p = floor(v) and |p| >= 2, 0 <= c/p - c/v < c/(|p|*(|p|-1)).
    -- Truncation preserves order and costs at most one extra unit.
    quotients =
      [ Estimate (square (fromIntegral c * scale n), sort [Inverse x, Inverse y]) q (Lit 0)
          (T.Add (Lit 1) (T.Div (mag q) (T.Sub (mag p) (Lit 1))))
          [Equal p (uncast p), atLeast 2 (mag p)]
      | (Lit c, p) <- ctx.acSDivs, c > 0, c < 2 ^ (254 :: Int), let q = T.SDiv (Lit c) p
      , T.SAR (Lit n) (T.Mul x y) <- [uncast p], n < 255, signed128 x, signed128 y ]
    -- For two errors smaller than one, expanding (a+e)*(b+f)
    -- bounds the error by |a|+|b|+1. An exact operand has zero error.
    -- Dividing by the scale and flooring costs at most ceil(error/scale).
    products =
      [ Estimate (u * v / square (scale n), sort (xs <> ys))
          (T.SAR (Lit n) (T.Mul a b)) lo hi (gs <> hs)
      | (n, a, b) <- ctx.acScaledMuls, let (u, xs, gs) = factor a, let (v, ys, hs) = factor b
      , not (null gs && null hs)
      , let (lo, hi) = errors n (a, xs, null gs) (b, ys, null hs) ]
    -- Truncating both factors towards zero can only reduce the magnitude.
    -- For a positive exact product the final floor can only round down.
    -- For a negative product it can exceed the truncated reference by
    -- at most floor(error/scale), or undershoot it by one.
    errors n (a, [Inverse _], _) (b, [Inverse _], _) =
      let loss = T.SHR (Lit n) (T.Add (Lit 1) (T.Add (mag a) (mag b)))
      in (T.Add (Lit 1) loss, loss)
    errors n (a, _, True) (_, xs, _) = oneRounded n a xs
    errors n (_, xs, _) (b, _, True) = oneRounded n b xs
    errors n (a, _, _) (b, _, _) =
      let loss = T.Add (Lit 1) (T.SHR (Lit n) (T.Add (mag a) (mag b)))
      in (loss, loss)
    -- Multiplying a floor by a negative number reverses its direction.
    oneRounded n x xs =
      let loss = T.Add (Lit 1) (T.SHR (Lit n) (mag x))
          negative = T.SLT x (Lit 0)
      in case xs of
        [Inverse _] -> (loss, loss)
        _ -> (T.ITE negative (Lit 0) loss, T.ITE negative loss (Lit 0))
    factor v = case uncast v of
      T.SDiv (Lit c) x | signed128 x, c /= 0, c < 2 ^ (255 :: Int) ->
        (square (fromIntegral c), [Inverse x], [nonZero x, Equal v (uncast v)])
      T.SAR (Lit n) (T.Mul x y) | signed128 x, signed128 y, n < 255 ->
        (1 / square (scale n), [Direct x, Direct y], [Equal v (uncast v)])
      r | Just (p@(T.SHL (Lit n) x), seed, bound) <- lookup r rootInputs, n <= 127 ->
        (scale n, [Radical x], Equal v r : atMost (maxBound `div` (2 ^ n)) x : rootGuards bound p seed)
      _ -> (1, [Direct v], [])
    rootInputs = [(r, (p, seed, bound)) | (p, r, seed, bound) <- roots]
    -- Discarding fractional bits before taking a root loses at most
    -- sqrt(2^n) after scaling, since |sqrt(a)-sqrt(b)| <= sqrt(|a-b|).
    radicals =
      [ Estimate (scale n / scale k, sort [Radical x, Radical y]) r
          (Lit (2 ^ ((n + 1) `div` 2))) (Lit 0)
          ([Equal v (uncast v), atMost (maxBound `div` (2 ^ n)) v, fitsU128 x, fitsU128 y]
            <> rootGuards bound p seed)
      | (p@(T.SHL (Lit n) v), r, seed, bound) <- roots, n <= 127
      , T.SAR (Lit k) (T.Mul x y) <- [uncast v], k < 255, signed128 x, signed128 y ]

-- | The clauses of a single lemma instance. Each is the sound fact, with its
-- no-overflow / divisor guard as premises where one is required.
emitLemma :: Enc -> LemmaInst -> Err [Clause]

-- commutativity: abst_evm_bvmul(a,b) = abst_evm_bvmul(b,a), so lemma terms
-- match the props regardless of operand order.
emitLemma enc (Comm a b) = do
  aenc <- enc a; benc <- enc b
  let m1 = mulSMT (a, aenc) (b, benc)
      m2 = mulSMT (b, benc) (a, aenc)
  pure [ Clause "" [] $ "(=" `sp` m1 `sp` m2 <> ")" ]

-- 0/1 identities pinning the otherwise-free UF: x*0 = 0*y = 0, x*1 = x, 1*y = y
emitLemma enc (Identity a b) = do
  aenc <- enc a; benc <- enc b
  let m = mulSMT (a, aenc) (b, benc)
  pure [ Clause "x = 0" [Equal a (Lit 0)] $ "(=" `sp` m `sp` zero <> ")"
       , Clause "y = 0" [Equal b (Lit 0)] $ "(=" `sp` m `sp` zero <> ")"
       , Clause "x = 1" [Equal a (Lit 1)] $ "(=" `sp` m `sp` benc <> ")"
       , Clause "y = 1" [Equal b (Lit 1)] $ "(=" `sp` m `sp` aenc <> ")"
       ]

-- div<->mul link (sound unconditionally, (a/b)*b <= a < 2^256 cannot
-- overflow): quotient*divisor <= dividend. Links the div and mul abstractions
-- and chains nested divisions.
emitLemma enc (DivMulLink a b) = do
  aenc <- enc a; benc <- enc b
  let q  = udivSMT aenc benc
      qb = mulSMT (T.Div a b, q) (b, benc)
  pure [ Clause "" [] $ "(bvule" `sp` qb `sp` aenc <> ")" ]

-- mul monotonicity (no-overflow guarded, hence sound):
--   x <= y => x*z <= y*z
emitLemma enc (MulMono x y z) = do
  xenc <- enc x; yenc <- enc y; zenc <- enc z
  let mxz = mulSMT (x, xenc) (z, zenc)
      myz = mulSMT (y, yenc) (z, zenc)
  pure [ Clause "" (noOverflow x z <> noOverflow y z <> [Le x y]) $
           "(bvule" `sp` mxz `sp` myz <> ")" ]

-- div monotonicity in the dividend (sound unconditionally):
--   x <= y => floor(x/z) <= floor(y/z)
emitLemma enc (DivMono x y z) = do
  xenc <- enc x; yenc <- enc y; zenc <- enc z
  let dxz = udivSMT xenc zenc
      dyz = udivSMT yenc zenc
  pure [ Clause "" [Le x y] $ "(bvule" `sp` dxz `sp` dyz <> ")" ]

-- div anti-monotonicity in the divisor (sound for nonzero divisors): a bigger
-- divisor yields a smaller-or-equal quotient.
--   y1 <= y2 && y1 != 0  =>  x/y2 <= x/y1
emitLemma enc (DivisorMono y1 y2 x) = do
  y1e <- enc y1; y2e <- enc y2; xe <- enc x
  let dxy1 = udivSMT xe y1e
      dxy2 = udivSMT xe y2e
  pure [ Clause "" [nonZero y1, Le y1 y2] $ "(bvule" `sp` dxy2 `sp` dxy1 <> ")" ]

-- mulDiv bound (sound under no-overflow of x*z): if one factor is <= the
-- divisor then dividing the product by it cannot exceed the other factor.
--   y <= z  =>  (x*y)/z <= x       x <= z  =>  (x*y)/z <= y
-- `a` is the original product expr, so the div term matches the prop exactly.
emitLemma enc (MulDivBound a x y z) = do
  ae <- enc a; xe <- enc x; ye <- enc y; ze <- enc z
  let dv = udivSMT ae ze
  pure [ Clause "y <= z" (Le y z : noOverflow x z) $ "(bvule" `sp` dv `sp` xe <> ")"
       , Clause "x <= z" (Le x z : noOverflow y z) $ "(bvule" `sp` dv `sp` ye <> ")" ]

-- Cancelling a nonzero factor is exact when the product cannot overflow.
emitLemma enc (MulDivExact a x y z) = do
  ae <- enc a; xe <- enc x; ye <- enc y; ze <- enc z
  let dv = udivSMT ae ze
      lemma n other = Clause n (nonZero z : noOverflow x y) $ "(=" `sp` dv `sp` other <> ")"
  pure $ [ lemma "y = z" xe | y == z ] <> [ lemma "x = z" ye | x == z ]

-- b != 0 => (a/b)*b + a%b == a; the quotient product cannot overflow.
emitLemma enc (DivModEuclid a b) = do
  ae <- enc a; be <- enc b
  let q  = udivSMT ae be
      qb = mulSMT (T.Div a b, q) (b, be)
      r  = "(" <> abstFnName IsUMod `sp` ae `sp` be <> ")"
  pure [ Clause "" [nonZero b] $ "(= (bvadd" `sp` qb `sp` r <> ")" `sp` ae <> ")" ]

-- Without overflow, MULMOD equals the ordinary product's remainder.
-- For modulus 2^256-1, two 128-bit factors give a product below the modulus.
emitLemma enc (MulModCollapse a b c) = do
  ae <- enc a; be <- enc b; ce <- enc c
  let mm   = mulModSMT ae be ce
      prod = mulSMT (a, ae) (b, be)
  pure $ [ Clause "remainder" (nonZero c : noOverflow a b) $
             "(=" `sp` mm `sp` "(" <> abstFnName IsUMod `sp` prod `sp` ce <> "))"
         , Clause "below modulus" [nonZero c] $ "(bvult" `sp` mm `sp` ce <> ")"
         , Clause "zero modulus" [Equal c (Lit 0)] $ "(=" `sp` mm `sp` zero <> ")" ]
      <> [ Clause "max modulus" (noOverflow a b) $ "(=" `sp` mm `sp` prod <> ")"
         | Lit m <- [c], m == maxBound ]

-- With h <= x/y and f <= y, (x/y - h)*f <= x, including EVM DIV by zero.
-- The exact product fits in a word. At the modulus itself its residue is zero.
emitLemma enc (DivMulModCollapse a b x guards) = do
  ae <- enc a; be <- enc b; xe <- enc x
  let m = wordAsBV (maxBound :: W256)
      prod = mulSMT (a, ae) (b, be)
      bounds = [ Le lo hi | (lo, hi) <- guards ]
      atModulus = T.Mul a b
      fact residue = "(and (bvule" `sp` prod `sp` xe <> ") (=" `sp` mulModSMT ae be m `sp` residue <> "))"
  pure [ Clause "product = modulus" (bounds <> [Equal atModulus (Lit maxBound)]) (fact zero)
       , Clause "product < modulus" (bounds <> [Differ atModulus (Lit maxBound)]) (fact prod) ]

-- EVM DIV returns zero for a zero divisor.
emitLemma enc (DivBound a b) = do
  ae <- enc a; be <- enc b
  pure [ Clause "" [] $ "(bvule" `sp` udivSMT ae be `sp` ae <> ")" ]

-- Two uint128 operands attain their greatest product when both are maximal.
emitLemma enc (ProductBound a b) = do
  ae <- enc a; be <- enc b
  let maxSquare = wordAsBV (((2 :: W256) ^ (128 :: Int) - 1) ^ (2 :: Int))
  pure [ Clause "" (noOverflow a b) $ "(bvule" `sp` mulSMT (a, ae) (b, be) `sp` maxSquare <> ")" ]

-- A product of two signed 128-bit operands fits in a signed word.
emitLemma enc (SignedProduct x y) = do
  xe <- enc x; ye <- enc y; p <- enc (T.Mul x y)
  let bound = wordAsBV (2 ^ (254 :: Int) :: W256)
  pure [ Clause "range" [] $ "(bvule" `sp` smtAbsolute p `sp` bound <> ")"
       , Clause "sign" [nonZero x, nonZero y] $
           "(ite" `sp` smtSameSign xe ye `sp` "(bvsgt" `sp` p `sp` zero <> ") (bvslt" `sp` p `sp` zero <> "))" ]

-- Multiplying an inequality by a negative factor reverses its direction.
-- Both products fit in a signed word. Only the raw products occur here.
emitLemma enc (SignedMulMono c x y) = do
  xe <- enc x; ye <- enc y
  p <- enc (T.Mul x y); q <- enc (T.Mul (Lit c) y)
  let less = "(bvslt" `sp` xe `sp` wordAsBV c <> ")"
      negative = "(bvslt" `sp` ye `sp` zero <> ")"
  pure [ Clause "" [] $
    "(ite (=" `sp` less `sp` negative <> ") (bvsge" `sp` p `sp` q <> ") (bvsle" `sp` p `sp` q <> "))" ]

-- With leading bits at i and j, the product magnitude is at least
-- 2^(i+j). An arithmetic shift rounds negative products away from zero.
emitLemma enc (ProductSize n x y) = do
  xe <- enc x; ye <- enc y
  scaled <- enc (T.SAR (Lit n) (T.Mul x y))
  let leading a = "(clz256" `sp` smtAbsolute a <> ")"
  pure [ Clause "" [nonZero x, nonZero y] $
    "(bvule (bvadd" `sp` leading scaled `sp` wordAsBV (255 - n)
     <> ") (bvadd" `sp` leading xe `sp` leading ye <> "))" ]

-- An exact identity modulo 2^256, independent of signedness or rounding.
emitLemma enc (ProductSum x v y z) = do
  total <- enc (T.Mul x v); a <- enc (T.Mul x y); b <- enc (T.Mul x z)
  pure [ Clause "" [Equal v (T.Add y z)] $
    "(=" `sp` total `sp` "(bvadd" `sp` a `sp` b <> "))" ]

-- For u = sqrt(p), Newton's method squares |r-u|/(r+u), initially
-- at most 1/3. After k steps 2u/(3^(2^k)-1) < 1/2 under the bound
-- computed above. Rounding down stays above floor(u) after the first
-- step. A bounce from floor(u) to its successor requires p >= r*(r+2).
-- In either case min(r,p/r) is the floor root. All sums fit in 256 bits.
emitLemma enc (IntegerRoot bound p seed r) = do
  pe <- enc p; se <- enc seed; re <- enc r; sq <- enc (T.Mul r r)
  let guards = rootGuards bound p seed
  pure [ Clause "" guards $
           "(and (bvule" `sp` se `sp` re <> ") (bvult" `sp` re `sp` "(bvadd" `sp` se `sp` se <> "))"
           <> " (bvule" `sp` sq `sp` pe <> ") (bvule (bvsub" `sp` pe `sp` sq <> ") (bvadd" `sp` re `sp` re <> ")))" ]

-- Compare a product of magnitudes against a square, one factor at a
-- time. For strict lower bounds (s+1)^2 = s^2 + 2s + 1.
emitLemma enc (SquareOrder x y s) = do
  a <- smtAbsolute <$> enc x
  b <- smtAbsolute <$> enc y
  p <- smtAbsolute <$> enc (T.Mul x y)
  se <- enc s; sq <- enc (T.Mul s s)
  let both op = "(and (" <> op `sp` a `sp` se <> ") (" <> op `sp` b `sp` se <> "))"
  pure [ Clause "" [fitsU128 s] $
    "(and (=>" `sp` both "bvult" `sp` "(bvult" `sp` p `sp` sq <> "))"
    <> " (=>" `sp` both "bvugt" `sp` "(bvugt" `sp` p `sp` "(bvadd" `sp` sq `sp` "(bvadd" `sp` se `sp` se <> ")))))" ]

-- Squaring commutes with doubling the shift, including when the product wraps.
emitLemma enc (ShiftedSquare x z shift) = do
  a <- enc (T.Mul z z)
  b <- enc (T.SHL (T.Add shift shift) (T.Mul x x))
  pure [ Clause "" [atMost 127 shift, Equal z (T.SHL shift x)] $ "(=" `sp` a `sp` b <> ")" ]

-- Negation distributes modulo 2^256 provided a narrowing cast kept the negation.
emitLemma enc (NegatedProduct a b x y) = do
  p <- enc (T.Mul a b); original <- enc (T.Mul x y)
  let guards = [ Equal v (T.Sub (Lit 0) u) | (v, u) <- [(a, x), (b, y)], v /= u ]
      rhs = if length guards == 1 then "(bvneg" `sp` original <> ")" else original
  pure [ Clause "" guards $ "(=" `sp` p `sp` rhs <> ")" ]

-- A quotient of an m-bit dividend by a k-bit divisor is at least
-- 2^(m-k-1). The sign rule excludes minInt / -1.
emitLemma enc (QuotientSize a b) = do
  ae <- enc a; be <- enc b; q <- enc (T.SDiv a b)
  let leading x = "(clz256" `sp` smtAbsolute x <> ")"
  pure [ Clause "magnitude" [] $ "(bvule" `sp` smtAbsolute q `sp` smtAbsolute ae <> ")"
       , Clause "width" [nonZero b] $
           "(bvule (bvadd" `sp` leading q `sp` leading be <> ") (bvadd" `sp` leading ae `sp` wordAsBV (256 :: W256) <> "))"
       , Clause "sign" [nonZero b, Differ a (Lit (2 ^ (255 :: Int)))] $
           "(and (= (distinct" `sp` q `sp` zero <> ") (bvule" `sp` smtAbsolute be `sp` smtAbsolute ae <> "))"
           <> " (=> (distinct" `sp` q `sp` zero <> ") (= (bvsge" `sp` q `sp` zero <> ")" `sp` smtSameSign ae be <> ")))" ]

-- Compare floor(A/B) with any nonnegative candidate D using D*B.
-- If D is too small, the distance is floor((A-D*B)/B), with at most
-- bits(A-D*B) - bits(B) + 1 bits.
emitLemma enc (QuotientPivot a b d) = do
  x <- smtAbsolute <$> enc a; y <- smtAbsolute <$> enc b
  h <- smtAbsolute <$> enc (T.SDiv a b); k <- smtAbsolute <$> enc d
  let (l, r) = magnitudes b d
  p <- enc (T.Mul l r)
  let guards = nonZero b : noOverflow l r
      remn = "(bvsub" `sp` x `sp` p <> ")"
  pure [ Clause "order" guards $
           "(= (bvule" `sp` k `sp` h <> ") (bvule" `sp` p `sp` x <> "))"
       , Clause "remainder" guards $
           "(=> (=" `sp` k `sp` h <> ") (bvult" `sp` remn `sp` y <> "))"
       , Clause "distance" guards $
           "(=> (bvult" `sp` k `sp` h <> ") (bvule (bvadd (_ bv255 256) (clz256" `sp` remn <> "))"
           <> " (bvadd (clz256 (bvsub" `sp` h `sp` k <> ")) (clz256" `sp` y <> "))))" ]

-- Compare two fractions after cancelling a common power of two in
-- their numerators. Truncating the magnitudes preserves weak ordering.
emitLemma enc (CrossMultiply n x b c d) = do
  h <- smtAbsolute <$> enc (T.SDiv (T.SHL (Lit n) x) b)
  k <- smtAbsolute <$> enc (T.SDiv (Lit c) d)
  let (l, r) = magnitudes x d
  p <- enc (T.Mul l r)
  y <- smtAbsolute <$> enc b
  let v = "(bvmul" `sp` wordAsBV (c `div` (2 ^ n)) `sp` y <> ")"
      compareQ u w i j = "(=> (bvule" `sp` u `sp` w <> ") (bvule" `sp` i `sp` j <> "))"
  pure [ Clause "" ([nonZero b, nonZero d] <> noOverflow l r) $
           "(and" `sp` compareQ p v h k `sp` compareQ v p k h <> ")" ]

-- floor(n/(a*b)) = floor(floor(n/b)/a) when the product fits.
-- The inner quotient is available as the magnitude of an SDIV.
emitLemma enc (SplitDivisor n d a b p) = do
  lhs <- enc (T.Div (Lit n) p)
  rhs <- enc (T.Div (mag (T.SDiv (Lit n) d)) a)
  pure [ Clause "" (Equal b (mag d) : noOverflow a b) $ "(=" `sp` lhs `sp` rhs <> ")" ]

-- Two intervals around the same mathematical value must intersect.
-- Each radius is below 2^254, so both signed differences fit.
emitLemma enc (Overlap a b) = do
  let upper x y = do
        u <- enc x.approximation; v <- enc y.approximation
        bound <- enc (T.Add x.above y.below)
        pure $ "(bvsle (bvsub" `sp` u `sp` v <> ")" `sp` bound <> ")"
  left <- upper a b
  right <- upper b a
  pure [ Clause "" (a.conditions <> b.conditions) $ "(and" `sp` left `sp` right <> ")" ]

-- SDIV truncates toward zero. The remainder has the dividend's sign and
-- magnitude below |b|, including a zero remainder for minInt / -1 modulo 2^256.
emitLemma enc (SignedDivMul a b v) = do
  ae <- enc a; be <- enc b; p <- enc (T.Mul b v)
  let magnitude = "(ite (bvslt" `sp` ae `sp` zero <> ") (bvsub" `sp` p `sp` ae <> ") (bvsub" `sp` ae `sp` p <> "))"
  pure [ Clause "" [nonZero b, Equal v (T.SDiv a b)] $
    "(bvult" `sp` magnitude `sp` smtAbsolute be <> ")" ]

-- floor(x*A/B)*B <= x*A, so dividing back by A cannot increase x.
emitLemma enc (RoundTrip outerNum aA x guards) = do
  oe <- enc outerNum; ae <- enc aA; xe <- enc x
  let dv = udivSMT oe ae
  pure [ Clause "" (nonZero aA : noOverflow x aA <> [ Equal whole branch | (whole, branch) <- guards ]) $
           "(bvule" `sp` dv `sp` xe <> ")" ]

-- const-mul monotonicity (sound, no-overflow guarded): x <= y => c*x <= c*y.
-- c is concrete, so the exact bound floor((2^256-1)/c) is computed at encode
-- time and the guard is one comparison. c*x stays a native bvmul; the lemma
-- lets the solver order two such products without bit-blasting the multiply.
emitLemma enc (ConstMulMono c x y) = do
  xe <- enc x; ye <- enc y
  let cbv  = wordAsBV c
      cx   = "(bvmul" `sp` cbv `sp` xe <> ")"
      cy   = "(bvmul" `sp` cbv `sp` ye <> ")"
      bnd  = (maxBound :: W256) `div` c  -- largest x with c*x < 2^256
  pure [ Clause "" [atMost bnd x, atMost bnd y, Le x y] $ "(bvule" `sp` cx `sp` cy <> ")" ]

-- const cancellation (sound, no-overflow guarded): (c1*x)/c2 == (c1/c2)*x
-- when c2 | c1 — the precision-scaling wrapper, e.g. amount*1e18/1e6.
-- `a` is the dividend expr (c1*x), kept so the div term matches the prop.
emitLemma enc (ConstCancel a c1 c2 x) = do
  ae <- enc a; xe <- enc x
  let c2bv = wordAsBV c2
      k    = c1 `div` c2                 -- exact, since c2 | c1
      rhs  = if k == 1 then xe else "(bvmul" `sp` wordAsBV k `sp` xe <> ")"
      dv   = udivSMT ae c2bv
  pure [ Clause "" [atMost ((maxBound :: W256) `div` c1) x] $ "(=" `sp` dv `sp` rhs <> ")" ]

-- nested-division collapse (sound floor identity, no guard needed):
-- (A/c1)/c2 == A/(c1*c2) for literal c1,c2 with c1*c2 < 2^256,
-- e.g. x*rate/1e9/1e18 == x*rate/1e27.
emitLemma enc (NestedDiv innerA c1 c2) = do
  ae <- enc innerA
  let inner     = udivSMT ae (wordAsBV c1)
      outer     = udivSMT inner (wordAsBV c2)
      collapsed = udivSMT ae (wordAsBV (c1 * c2))
  pure [ Clause "" [] $ "(=" `sp` outer `sp` collapsed <> ")" ]

-- fraction-reduce (sound, no-overflow guarded): (c1*x)/c2 == x/(c2/c1) when
-- c1 | c2 — the mirror of const-cancel (multiply by small, divide by large,
-- e.g. x*1e6/1e18 == x/1e12). Under the guard c1*x is exact, and
-- floor(c1*x / (c1*k)) = floor(x/k).
emitLemma enc (FracReduce a c1 c2 x) = do
  ae <- enc a; xe <- enc x
  let k    = c2 `div` c1                 -- exact and >= 2, since c1 | c2 and c2 /= c1
      dv   = udivSMT ae (wordAsBV c2)   -- (c1*x)/c2
      rhs  = udivSMT xe (wordAsBV k)    -- x/(c2/c1)
  pure [ Clause "" [atMost ((maxBound :: W256) `div` c1) x] $ "(=" `sp` dv `sp` rhs <> ")" ]

-- ceilDiv-cancel (sound, guarded): pins the abstracted divide inside
-- OpenZeppelin's Math.ceilDiv(c1*x, c2) = (c1*x - 1)/c2 + 1. When c2 | c1,
-- write c1 = c2*m: floor((c2*m*x - 1)/c2) = m*x - 1 for m*x >= 1, so with the
-- ceilDiv's +1 the quote is exactly (c1/c2)*x. Guarded by x >= 1 (the ceilDiv
-- ITE handles x==0) and no-overflow. `a` is the (c1*x - 1) dividend expr.
emitLemma enc (CeilDivCancel a c1 c2 x) = do
  ae <- enc a; xe <- enc x
  let m    = c1 `div` c2                 -- exact, since c2 | c1
      mx   = if m == 1 then xe else "(bvmul" `sp` wordAsBV m `sp` xe <> ")"
      dv   = udivSMT ae (wordAsBV c2)   -- (c1*x - 1)/c2
      rhs  = "(bvsub" `sp` mx `sp` one <> ")"                     -- (c1/c2)*x - 1
  pure [ Clause "" [atLeast 1 x, atMost ((maxBound :: W256) `div` c1) x] $
           "(=" `sp` dv `sp` rhs <> ")" ]

-- scaled-product telescoping (sound, no-overflow guarded). For products
-- sharing factor a whose other factors differ by a literal k with c | k:
--   floor(a*b/c) == floor(a*(b-k)/c) + a*(k/c)
-- Sound: a*b = a*(b-k) + a*k and a*k is an exact multiple of c, so removing it
-- shifts the floor by exactly a*(k/c). The only lemma pinning the EXACT
-- difference of two abstract products (value-change accounting, e.g.
-- susds*rate/1e27 - susds). b >= k in the guard rules out wraparound in b-k.
emitLemma enc (Telescope a b k c) = do
  ae <- enc a; be <- enc b
  let m       = k `div` c                       -- exact, since c | k
      cbv     = wordAsBV c
      full    = mulSMT (a, ae) (b, be)
      stepped = mulSMT (a, ae) (T.Sub b (Lit k), "(bvsub" `sp` be `sp` wordAsBV k <> ")")
      dFull   = udivSMT full cbv
      dStep   = udivSMT stepped cbv
      coeff   = if m == 1 then ae else "(bvmul" `sp` wordAsBV m `sp` ae <> ")"
      rhs     = "(bvadd" `sp` dStep `sp` coeff <> ")"
  pure [ Clause "" (noOverflow a b <> [atLeast k b]) $ "(=" `sp` dFull `sp` rhs <> ")" ]

-- dividend step (sound, guarded): dividends k apart give quotients at most
-- ceil(k/z) <= k apart, so with k = 1 a ceilDiv (x - 1)/z + 1 is at least x/z.
--   z != 0 && x >= k  =>  (x-k)/z <= x/z <= (x-k)/z + k
-- The sum cannot wrap: (x-k)/z + k <= x.
emitLemma enc (DivStep x k z) = do
  xe <- enc x; ze <- enc z; se <- enc (T.Sub x (Lit k))
  let kbv  = wordAsBV k
      dx   = udivSMT xe ze
      ds   = udivSMT se ze
      grd  = [nonZero z, atLeast k x]
  pure [ Clause "lower" grd $ "(bvule" `sp` ds `sp` dx <> ")"
       , Clause "upper" grd $ "(bvule" `sp` dx `sp` "(bvadd" `sp` ds `sp` kbv <> "))" ]

-- remainder cancellation (sound, no-overflow guarded): when c*q + r is exact
-- and r < c, floor((c*q + r)/c) = q. `a` is the (r + c*q) dividend expr.
emitLemma enc (RemCancel a r c q) = do
  ae <- enc a; qe <- enc q
  let dv  = udivSMT ae (wordAsBV c)
      bnd = ((maxBound :: W256) - r) `div` c  -- largest q with c*q + r < 2^256
  pure [ Clause "" [atMost bnd q] $ "(=" `sp` dv `sp` qe <> ")" ]

-- const-div bound (sound, no-overflow guarded): dividing by c undoes
-- multiplying by c, and division is monotone, so
--   a <= c*x  =>  a/c <= x        c*x <= a  =>  x <= a/c
-- e.g. a round trip x*1e27/r*r/1e27 against x, where r*(..) <= x*1e27.
emitLemma enc (ConstDivBound a c x) = do
  ae <- enc a; xe <- enc x
  let cbv = wordAsBV c
      dv  = udivSMT ae cbv
      grd = atMost ((maxBound :: W256) `div` c) x
      cx  = T.Mul (Lit c) x
  pure [ Clause "a <= c*x" [grd, Le a cx] $ "(bvule" `sp` dv `sp` xe <> ")"
       , Clause "c*x <= a" [grd, Le cx a] $ "(bvule" `sp` xe `sp` dv <> ")" ]

-- ceilDiv fraction reduction (sound, guarded): the mirror of ceilDiv-cancel,
-- for c1 | c2 with k = c2/c1, e.g. ceilDiv(x*1e27, 1e30) against x/1000.
-- c1*x - 1 = c1*(x-1) + (c1-1) and c1*(x mod k) + c1 - 1 < c1*k, so
-- floor((c1*x - 1)/c2) = floor((x-1)/k), which is x/k or one less.
emitLemma enc (CeilFracReduce a c1 c2 x) = do
  ae <- enc a; xe <- enc x
  let dv  = udivSMT ae (wordAsBV c2)
      xk  = udivSMT xe (wordAsBV (c2 `div` c1))
  pure [ Clause "" [atLeast 1 x, atMost ((maxBound :: W256) `div` c1) x] $
           "(and (bvule" `sp` dv `sp` xk <> ") (bvule" `sp` xk `sp` "(bvadd" `sp` dv `sp` one <> ")))" ]

-- remainder bound (sound; a%0 = 0 in the EVM): a%b <= a, and a%b < b for
-- b /= 0, e.g. what forge-std's bound() returns stays within its range.
emitLemma enc (RemBound a b) = do
  ae <- enc a; be <- enc b
  let r = "(" <> abstFnName IsUMod `sp` ae `sp` be <> ")"
  pure [ Clause "a%b <= a" [] $ "(bvule" `sp` r `sp` ae <> ")"
       , Clause "a%b < b" [nonZero b] $ "(bvult" `sp` r `sp` be <> ")" ]

-- | @x - 1@, also in the @x + (2^256-1)@ form the simplifier may leave.
minusOne :: Expr EWord -> Maybe (Expr EWord)
minusOne = \case
  T.Sub x (Lit 1) -> Just x
  T.Add (Lit c) x | c == maxBound -> Just x
  T.Add x (Lit c) | c == maxBound -> Just x
  _ -> Nothing

-- | Both operand orders of each product, so monotonicity fires regardless of
-- how the simplifier ordered the operands.
bothOrders :: [(Expr EWord, Expr EWord)] -> [(Expr EWord, Expr EWord)]
bothOrders xs = nubOrd (xs <> [ (b, a) | (a, b) <- xs ])

uncast :: Expr EWord -> Expr EWord
uncast (T.SEx _ v) = v
uncast v = v

-- | Both operand orders, including literal factors.
mulPairs :: Expr EWord -> [(Expr EWord, Expr EWord)]
mulPairs (T.Mul u v) = nubOrd [(u, v), (v, u)]
mulPairs _           = []

-- | Candidate branches; callers must guard matches against the original ITE.
unIte :: Expr EWord -> [Expr EWord]
unIte (T.ITE _ t f) = concatMap unIte [t, f]
unIte e             = [e]

-- | Ordered pairs (x, y, z) where (x,z) and (y,z) both occur (shared 2nd
-- operand): products by a common factor, or divisions by a common divisor.
sharedPairs :: [(Expr EWord, Expr EWord)] -> [(Expr EWord, Expr EWord, Expr EWord)]
sharedPairs xs = [ (x, y, z) | (x, z) <- xs, (y, z') <- xs, z == z', x /= y ]

-- | Ordered pairs (y1, y2, x) where (x,y1) and (x,y2) both occur (shared 1st
-- operand): divisions of the same dividend by different divisors.
divisorPairs :: [(Expr EWord, Expr EWord)] -> [(Expr EWord, Expr EWord, Expr EWord)]
divisorPairs xs = [ (y1, y2, x) | (x, y1) <- xs, (x', y2) <- xs, x == x', y1 /= y2 ]

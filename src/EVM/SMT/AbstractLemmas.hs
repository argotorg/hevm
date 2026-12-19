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
  , productRange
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

import Control.Monad (guard)
import Data.Containers.ListUtils (nubOrd)
import Data.List (sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, mapMaybe)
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
  | SignedProductRange (Expr EWord) (Expr EWord) W256 W256
  | FactorOrder (Expr EWord) (Expr EWord) (Expr EWord)
  | DivisorRange (Expr EWord) (Expr EWord) (Expr EWord) W256 W256 [Premise]
  | SignedMulOrder (Expr EWord) (Expr EWord) (Expr EWord)
  | MulLinear (Expr EWord) (Expr EWord) (Expr EWord)
  | Roundoff (Expr EWord) (Expr EWord) [Premise]
  | MulMagnitude (Expr EWord) (Expr EWord)
  | MulQuotient (Expr EWord) (Expr EWord) W256 (Expr EWord, Expr EWord)
  | MulNegation (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | SDivRemainder (Expr EWord) (Expr EWord) (Expr EWord)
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
  SignedProductRange{} -> "signed product range"
  FactorOrder{} -> "quotient and factor order"
  DivisorRange{} -> "weighted divisor range"
  SignedMulOrder{} -> "signed multiplication order"
  MulLinear{} -> "multiplication linearity"
  Roundoff{} -> "roundoff bound"
  MulMagnitude{} -> "product magnitude"
  MulQuotient{} -> "product of a quotient"
  MulNegation{} -> "multiplication by a negation"
  SDivRemainder{} -> "signed remainder bound"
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
  Roundoff _ e gs -> [(a,b) | (IsUDiv,a,b) <- collectFrom collectDivMods (PEq e (Lit 0) : map premiseProp gs)]
  FracReduce _ c1 c2 x -> [(x, Lit (c2 `div` c1))]
  CeilFracReduce _ c1 c2 x -> [(x, Lit (c2 `div` c1))]
  _ -> []

-- A full product introduced when bounding the product of a quotient.
lemmaMuls :: LemmaInst -> [(Expr EWord, Expr EWord)]
lemmaMuls (MulQuotient _ _ _ ab) = [ab]
lemmaMuls (Roundoff _ e gs) = collectFrom collectMuls (PEq e (Lit 0) : map premiseProp gs)
lemmaMuls _ = []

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
  <> [ DivisorMono y1 y2 x | (y1, y2, x) <- divisorPairs (ctx.acUDivs) ]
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
  <> [ SignedProductRange a b lo hi | (a, b, lo, hi) <- bounded ]
  <> concat [ FactorOrder x y d : divisorRange x y d
            | (T.Mul x y, d) <- ctx.acUDivs, isJust (productRange x y) ]
     -- Reuse comparisons from the query. Both symbolic products must
     -- already have bounds. Check a product by a literal on demand.
  <> [ SignedMulOrder x y z
     | (x, z) <- factors, (v, y) <- comparisons, x == v, x /= y, y /= Lit 0
     , case y of
         Lit{} -> isJust (productRange y z)
         _ -> x < y && (y, z) `elem` factors ]
  <> [ MulLinear x t rhs
     | (x, t) <- products, (op, a, b) <- linear (underCast t)
     , (x, a) `elem` products, (x, b) `elem` products
     , let rhs = op (T.Mul x a) (T.Mul x b) ]
  <> mapMaybe roundoff ctx.acDifferences
  <> [ MulMagnitude a b | (a, b, _, _) <- bounded ]
  <> [ MulMagnitude (Lit c) x | (c, x) <- ctx.acConstMuls, isJust (productRange (Lit c) x) ]
  <> [ MulQuotient x q d ab
     | (x, q, v, d) <- divisions
     , Just (ab : _ : _) <- [Map.lookup (key x v) fullProducts] ]
  <> [ MulNegation a b x y
     | (a, b) <- ctx.acMuls, let x = unneg a, let y = unneg b
     , (x, y) /= (a, b), (x, y) `elem` products ]
  <> [ SDivRemainder a b q
     | (q, b) <- products, T.SDiv a d <- [underCast q], d == b ]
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
    products = bothOrders ctx.acMuls
    -- Look through SIGNEXTEND for candidates only. The clauses check
    -- that the cast preserved the value before using the identity.
    underCast :: Expr EWord -> Expr EWord
    underCast (T.SEx _ e) = e
    underCast e = e
    linear :: Expr EWord -> [(Expr EWord -> Expr EWord -> Expr EWord, Expr EWord, Expr EWord)]
    linear (T.Add a b) = [(T.Add, a, b)]
    linear (T.Sub a b) = [(T.Sub, a, b)]
    linear _ = []
    divisions = [(x, q, v, d) | (x, q) <- products, Just (v, d) <- [split (underCast q)]]
    split :: Expr EWord -> Maybe (Expr EWord, W256)
    split (T.Div v (Lit d)) | d > 1 = Just (v, d)
    split (T.SHR (Lit n) v) | n < 256, n > 0 = Just (v, 2 ^ n)
    split (T.SAR (Lit n) v) | n < 256, n > 0 = Just (v, 2 ^ n)
    split _ = Nothing
    -- Reuse a full product only if another term refers to it. MUL is
    -- associative and commutative modulo 2^256. Flatten just one level.
    fullProducts = Map.fromListWith (<>)
      [(key x v, [(x, v)]) | (x, v) <- [(x, v) | (x, _, v, _) <- divisions] <> ctx.acMuls]
    key x v = sort (parts x <> parts v)
    parts (T.Mul a b) = [a, b]
    parts e = [e]
    unneg e = case underCast e of
      T.Sub (Lit 0) x -> x
      _ -> e
    bounded = [(a, b, lo, hi) | (a, b) <- ctx.acMuls, Just (lo, hi) <- [productRange a b]]
    factors = bothOrders [(a, b) | (a, b, _, _) <- bounded]
    comparisons = bothOrders ctx.acSignedComparisons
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

-- Bounds are computed with unbounded integers. A product on a rectangle
-- reaches its extrema at the corners. Only use them if neither can wrap.
productRange :: Expr EWord -> Expr EWord -> Maybe (W256, W256)
productRange a b = do
  (al, ah) <- bounds a
  (bl, bh) <- bounds b
  let corners = [al * bl, al * bh, ah * bl, ah * bh]
      lo = minimum corners
      hi = maximum corners
  guard (lo >= negate signBit && hi < signBit)
  pure (fromInteger lo, fromInteger hi)
  where
    signBit = 2 ^ (255 :: Int)
    signed k = Just (negate (2 ^ k), 2 ^ k - 1)
    mask m = (0, toInteger m) <$ guard (toInteger m < signBit)
    bounds :: Expr EWord -> Maybe (Integer, Integer)
    bounds (Lit c) =
      let n = toInteger c
          v = if n < signBit then n else n - 2 * signBit
      in Just (v, v)
    bounds (T.SEx (Lit i) _) | i < 32 = signed (8*i + 7)
    bounds (T.SAR (Lit n) _) = signed (255 - min 255 n)
    bounds (T.SHR (Lit n) _) | n > 0 = Just (0, 2 ^ (256 - min 256 n) - 1)
    bounds (T.And (Lit m) _) = mask m
    bounds (T.And _ (Lit m)) = mask m
    bounds _ = Nothing

-- Bounds relative to the factors of an unsigned dividend p = m*M, 0 < m <= M.
-- If l*m <= d <= h*M then a*d + b*floor(p/d), for nonnegative weights,
-- is at most M * max (a*l + b/l) (a*h + b/h). The real function is convex,
-- so it suffices to check the two endpoints. For the lower bound,
-- d + floor(p/d) >= 2*m by (d-m)^2 >= 0 and integrality.
divisorRange :: Expr EWord -> Expr EWord -> Expr EWord -> [LemmaInst]
divisorRange x y divisor = do
  (seed, lo, hi) <- maybe [] pure (bounds 32 divisor)
  let lower = floor lo
      upper = if (hi - fromInteger (floor hi)) * fromInteger cap < 1 then floor hi else ceiling hi
      msb w = T.Sub (Lit 255) (T.CLZ w)
      -- For k = msb(seed), require 2^(2k) <= p < 2^(2k+2).
      -- Then m < 2^(k+1) and M >= 2^k, so m/2 <= seed <= 2*M.
      guards = [nonZero p, atMost (maxBound `div` 2) p, nonZero seed,
                Equal (msb seed) (T.SHR (Lit 1) (msb p))]
  guard (seed /= divisor && lower > 0 && upper * cap < modulus)
  pure (DivisorRange x y divisor (fromInteger lower) (fromInteger upper) guards)
  where
    p = T.Mul x y
    modulus = 2^(256 :: Int)
    cap = max (magnitudeCap x) (magnitudeCap y)
    -- Bound the size of rational coefficients, rounding outwards.
    roundUp t = fromInteger (ceiling (t * fromInteger modulus)) / fromInteger modulus
    bounds :: Int -> Expr EWord -> Maybe (Expr EWord, Rational, Rational)
    bounds 0 _ = Nothing
    bounds depth w =
      let (scale, body) = case w of
            T.SHR (Lit k) a | k < 256 -> (2^k, a)
            T.Div a (Lit k) | k > 0 -> (toInteger k, a)
            _ -> (1, w)
          terms = weights 8 body
          pairs = [(d, a, b) | (T.Div n d, b) <- Map.toList terms, n == p,
                               Just a <- [Map.lookup d terms], Map.size terms == 2]
      in case pairs of
        [(d,a,b)] -> do
          (seed,l,h) <- bounds (depth-1) d
          let f t = fromInteger a * t + fromInteger b / t
              top = max (f l) (f h)
              bottom = 2 * min a b `div` scale
          -- All partial sums and products have nonnegative coefficients.
          guard (bottom > 0 && top * fromInteger cap < fromInteger modulus)
          pure (seed, fromInteger bottom, roundUp (top / fromInteger scale))
        _ -> pure (w, 1/2, 2)
    weights :: Int -> Expr EWord -> Map.Map (Expr EWord) Integer
    weights 0 t = Map.singleton t 1
    weights k t = case t of
      T.Add a b -> Map.unionWith (+) (go a) (go b)
      T.Mul (Lit n) a -> fmap (* toInteger n) (go a)
      T.Mul a (Lit n) -> fmap (* toInteger n) (go a)
      T.SHL (Lit n) a | n < 256 -> fmap (* 2^n) (go a)
      _ -> Map.singleton t 1
      where go = weights (k-1)

magnitudeCap :: Expr EWord -> Integer
magnitudeCap t = case productRange (Lit 1) t of
  Just (l,h) -> max (mag l) (mag h)
  Nothing -> modulus `div` 2
  where
    modulus = 2^(256 :: Int)
    mag w = min (toInteger w) (modulus - toInteger w)

-- An exact rational monomial and a bound on the error of evaluating it
-- with EVM instructions. A radius of zero denotes equality. Otherwise
-- the absolute error is strictly smaller than the radius. Track an upper
-- bound in unbounded integers so that radius arithmetic cannot wrap.
type Radius = (Expr EWord, Integer)
data Estimate = Estimate Rational (Map.Map (Expr EWord) Int) Radius [Premise]

roundoff :: (Expr EWord, Expr EWord) -> Maybe LemmaInst
roundoff (x, y) = do
  Estimate c u (r,m) gs <- go 8 x
  Estimate d v (s,n) hs <- go 8 y
  guard (c == d && u == v && m+n > 0 && m+n < modulus)
  -- The difference is integral, so a strict radius R gives <= R-1.
  -- If both errors vanish at runtime (e.g. multiplication by zero),
  -- R-1 is maxBound and the clause is vacuous.
  pure (Roundoff (T.Sub x y) (plus (Lit maxBound) (plus r s)) (nubOrd (gs <> hs)))
  where
    modulus = 2^(256::Int)
    signed w = let n = toInteger w in if n < modulus `div` 2 then n else n - modulus
    exact = (Lit 0, 0)
    unit = (Lit 1, 1)
    atom t = pure (Estimate 1 (Map.singleton t 1) exact [])
    -- Collect constants before encoding, as in the word simplifier.
    split :: Expr EWord -> (W256, Expr EWord)
    split (Lit a) = (a, Lit 0)
    split (T.Add (Lit a) b) = (a, b)
    split a = (0, a)
    add (Lit 0) b = b
    add a (Lit 0) = a
    add a b = T.Add a b
    plus a b = let (k,t) = split a; (l,u) = split b in add (Lit (k+l)) (add t u)
    times (Lit 0) _ = Lit 0
    times _ (Lit 0) = Lit 0
    times (Lit 1) b = b
    times a (Lit 1) = a
    times a b = T.Mul a b
    magnitude :: Expr EWord -> Radius
    magnitude (Lit w) = let a = abs (signed w) in (Lit (fromInteger a), a)
    magnitude t = (T.ITE (T.SLT t (Lit 0)) (T.Sub (Lit 0) t) t, magnitudeCap t)
    -- Limit expansion of shared subexpressions. Opaque words are exact
    -- independent inputs, even when they are themselves computed values.
    go :: Int -> Expr EWord -> Maybe Estimate
    go _ (Lit w) = pure (Estimate (fromInteger (signed w)) mempty exact [])
    go 0 t = atom t
    go i t@(T.SEx _ a) = do
      Estimate c u e gs <- go (i-1) a
      if Map.member a u then atom t else pure (Estimate c u e (Equal t a : gs))
    go i (T.Mul a b) | isJust (productRange a b) = do
      Estimate c u (r,m) gs <- go (i-1) a
      Estimate d v (s,n) hs <- go (i-1) b
      let (aa,l) = magnitude a
          (bb,h) = magnitude b
          -- Expand (a + da)*(b + db) - a*b.
          e = plus (times aa s) (plus (times bb r) (times r s))
          limit = l*n + h*m + m*n
      guard (limit < modulus)
      pure (Estimate (c*d) (Map.filter (/=0) (Map.unionWith (+) u v)) (e,limit) (gs <> hs))
    go i (T.SAR (Lit n) a) | n < 256 = do
      Estimate c u (r,m) gs <- go (i-1) a
      let scale = 2^n
          e = if m == 0 then unit else (T.Add (Lit 2) (T.SHR (Lit n) r), 2 + m `div` scale)
      guard (snd e < modulus)
      pure (Estimate (c / fromInteger scale) u e gs)
    go i (T.SDiv a b) = do
      Estimate c u (r,m) gs <- go (i-1) a
      Estimate d v (s,n) hs <- go (i-1) b
      let (aa,l) = magnitude a
          (bb,h) = magnitude b
          factors = Map.filter (/=0) (Map.unionWith (+) u (Map.map negate v))
          noWrap = [Differ a (Lit (2^(255::Int))) | l == modulus `div` 2]
      guard (d /= 0 && n < modulus - 1)
      -- For exact inputs A,B with errors bounded by r,s and |b| > s,
      -- |a/b - A/B| <= (|b|*r + |a|*s) / (|b|*(|b|-s)).
      -- Add one for SDIV truncation and round the bound upwards.
      let num = if n == 0 then r else plus (times bb r) (times aa s)
          den = if n == 0 then bb else T.Mul (T.Sub bb s) bb
          positive = if n == 0 then nonZero b else Le (plus s (Lit 1)) bb
          limit = if n == 0 then m else h*m + l*n
          e = if m+n == 0 then unit else (T.Add (Lit 2) (T.Div num den), 2 + limit)
      guard (snd e < modulus && (n == 0 || h*h < modulus))
      pure (Estimate (c/d) factors e (positive : noWrap <> gs <> hs))
    go _ t = atom t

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

-- With no signed overflow, nonzero factors determine the product's sign.
emitLemma enc (SignedProductRange a b lo hi) = do
  ae <- enc a; be <- enc b
  let p = mulSMT (a, ae) (b, be)
  pure [ Clause "range" [] $
           "(and (bvsle" `sp` wordAsBV lo `sp` p <> ") (bvsle" `sp` p `sp` wordAsBV hi <> "))"
       , Clause "sign" [nonZero a, nonZero b] $
           "(ite" `sp` smtSameSign ae be `sp` "(bvsgt" `sp` p `sp` zero <> ") (bvslt" `sp` p `sp` zero <> "))" ]

-- For an unwrapped nonnegative product p = |x|*|y|, compare the
-- divisor with either factor to order p/d against the other one.
emitLemma enc (FactorOrder x y d) = do
  let p = T.Mul x y
  q <- enc (T.Div p d)
  de <- enc d
  a <- smtAbsolute <$> enc x
  b <- smtAbsolute <$> enc y
  let order u v = "(and (=> (bvule" `sp` u `sp` de <> ") (bvule" `sp` q `sp` v <> "))"
                  `sp` "(=> (bvule" `sp` de `sp` u <> ") (bvule" `sp` v `sp` q <> ")))"
  pure [Clause "" [nonZero d, atMost (maxBound `div` 2) p] (order u v) | (u,v) <- (a,b) : [(b,a) | x /= y]]

emitLemma enc (DivisorRange x y d lo hi gs) = do
  de <- enc d
  a <- smtAbsolute <$> enc x
  b <- smtAbsolute <$> enc y
  let scale 1 t = t
      scale k t = "(bvmul" `sp` wordAsBV k `sp` t <> ")"
      below t = "(bvule" `sp` scale lo t `sp` de <> ")"
      above t = "(bvule" `sp` de `sp` scale hi t <> ")"
      eitherFactor f = if x == y then f a else "(or" `sp` f a `sp` f b <> ")"
  pure [Clause "" gs $ "(and" `sp` eitherFactor below `sp` eitherFactor above <> ")"]

-- Both products fit. Multiplication by a negative factor reverses
-- order, and a zero factor makes the two products equal.
emitLemma enc (SignedMulOrder x y z) = do
  xe <- enc x; ye <- enc y; ze <- enc z
  let p = mulSMT (x, xe) (z, ze)
      q = mulSMT (y, ye) (z, ze)
  pure [ Clause "" [] $
    "(ite (= (bvslt" `sp` xe `sp` ye <> ") (bvslt" `sp` ze `sp` zero <> "))"
    `sp` "(bvsge" `sp` p `sp` q <> ") (bvsle" `sp` p `sp` q <> "))" ]

-- MUL is linear in either argument modulo 2^256, even if it wraps.
-- A narrowing cast must preserve the sum or difference.
emitLemma enc (MulLinear x t rhs) = do
  p <- enc (T.Mul x t)
  r <- enc rhs
  let guards = case t of
        T.SEx _ v -> [Equal t v]
        _ -> []
  pure [ Clause "" guards $ "(=" `sp` p `sp` r <> ")" ]

-- The exact monomials cancel. Taking the short distance modulo 2^256
-- can only reduce the absolute difference.
emitLemma enc (Roundoff diff bound guards) = do
  d <- enc diff; b <- enc bound
  pure [Clause "" guards $ "(bvule" `sp` smtAbsolute d `sp` b <> ")"]

-- For a nonzero product that fits in a signed word, the highest set bit
-- of its magnitude is at least the sum of the two operands' bit indices.
emitLemma enc (MulMagnitude a b) = do
  ae <- enc a; be <- enc b; p <- enc (T.Mul a b)
  let clz e = "(clz256" `sp` smtAbsolute e <> ")"
  pure [ Clause "" [nonZero a, nonZero b] $
    "(bvule (bvadd" `sp` clz p <> " (_ bv255 256)) (bvadd" `sp` clz ae `sp` clz be <> "))" ]

-- For v = q*d + r with 0 <= r < d, x*v - (x*q)*d is x*r modulo
-- 2^256. DIV, SHR and SAR all have this decomposition, including SAR
-- on negative words. Only the unsigned bound |x|*d needs to fit.
emitLemma enc (MulQuotient x q d (a, b)) = do
  xe <- enc x
  full <- enc (T.Mul a b)
  p <- enc (T.Mul x q)
  let absX = T.ITE (T.SLT x (Lit 0)) (T.Sub (Lit 0) x) x
      guards = Le absX (Lit (maxBound `div` d)) : case q of
        T.SEx _ v -> [Equal q v]
        _ -> []
      gap = "(bvsub" `sp` full `sp` "(bvmul" `sp` p `sp` wordAsBV d <> "))"
      r = "(ite (bvslt" `sp` xe `sp` zero <> ") (bvneg" `sp` gap <> ")" `sp` gap <> ")"
  pure [ Clause "" guards $
    "(bvule" `sp` r `sp` "(bvmul" `sp` smtAbsolute xe `sp` wordAsBV d <> "))" ]

-- Negation distributes over MUL even when the product wraps.
emitLemma enc (MulNegation a b x y) = do
  p <- enc (T.Mul a b)
  let changes = [(u, T.Sub (Lit 0) v) | (u, v) <- [(a, x), (b, y)], u /= v]
      guards = [Equal u neg | (u, neg) <- changes, u /= neg]
      original = T.Mul x y
  rhs <- enc (if length changes == 1 then T.Sub (Lit 0) original else original)
  pure [ Clause "" guards $ "(=" `sp` p `sp` rhs <> ")" ]

-- SDIV truncates toward zero, so a - q*b has a's sign or is zero.
-- Even for minInt / -1 the modular subtraction gives zero.
emitLemma enc (SDivRemainder a b q) = do
  ae <- enc a
  be <- enc b
  r <- enc (T.Sub a (T.Mul q b))
  let magnitude = "(ite (bvslt" `sp` ae `sp` zero <> ") (bvneg" `sp` r <> ")" `sp` r <> ")"
      guards = nonZero b : [Equal q (T.SDiv a b) | q /= T.SDiv a b]
  pure [ Clause "" guards $ "(bvult" `sp` magnitude `sp` smtAbsolute be <> ")" ]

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

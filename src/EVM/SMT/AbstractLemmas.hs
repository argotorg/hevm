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
  , emitLemma
  , Clause(..)
  , Premise(..)
  , premiseProp
  , clauseLabel
  , renderClause
  ) where

import Data.Bits (countLeadingZeros)
import Data.Containers.ListUtils (nubOrd)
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
  | SignedScaledMul W256 (Expr EWord) (Expr EWord)
  | ScaledDistribute W256 (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | ScaledAssociate W256 (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | SignedProduct (Expr EWord) (Expr EWord)
  | NewtonProduct (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | NegatedProduct (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | SignedDivMul (Expr EWord) (Expr EWord) (Expr EWord)
  | DoubleInverse W256 (Expr EWord) (Expr EWord)
  | ReciprocalOrder (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
  | ReciprocalProduct W256 W256 (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord) (Expr EWord)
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
  SignedScaledMul{} -> "signed scaled product"
  ScaledDistribute{} -> "scaled distributivity"
  ScaledAssociate{} -> "scaled associativity"
  SignedProduct{} -> "signed product sign"
  NewtonProduct{} -> "geometric mean bounds"
  NegatedProduct{} -> "negated product"
  SignedDivMul{} -> "signed division remainder"
  DoubleInverse{} -> "double inverse"
  ReciprocalOrder{} -> "reciprocal order"
  ReciprocalProduct{} -> "product of signed quotients"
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
  FracReduce _ c1 c2 x -> [(x, Lit (c2 `div` c1))]
  CeilFracReduce _ c1 c2 x -> [(x, Lit (c2 `div` c1))]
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
  <> [ SignedScaledMul n x y | (n, x, y) <- ctx.acScaledMuls ]
  <> [ ScaledDistribute n x v y z
     | (n, x, v) <- scaled, T.Add y z <- [uncast v]
     , (n, x, y) `elem` scaled, (n, x, z) `elem` scaled ]
  <> [ ScaledAssociate n x yz z xy
     | (n, x, y, z, yz) <- triples, x < z
     , (m, z', y', x', xy) <- triples, (n, x, y, z) == (m, x', y', z') ]
  <> [ SignedProduct x y | (x, y) <- ctx.acMuls, signed128 x, signed128 y ]
  <> [ NewtonProduct x y seed r
     | (p@(T.Mul x y), r) <- ctx.acUDivs, signed128 x, signed128 y
     , Just seed <- [newtonSeed p 7 r] ]
  <> [ NegatedProduct a b x y
     | (a, b) <- ctx.acMuls, let x = unnegate a, let y = unnegate b
     , a /= x || b /= y, (x, y) `elem` products ]
  <> [ SignedDivMul a b v | (b, v) <- products, T.SDiv a d <- [uncast v], b == d ]
  <> [ DoubleInverse n d v
     | (Lit n, v) <- ctx.acSDivs, n /= 0, n < 2 ^ (255 :: Int)
     , T.SDiv (Lit m) d <- [uncast v], n == m ]
  <> [ ReciprocalOrder q (T.SDiv (T.SHL (Lit k) x) y) z (T.SDiv (Lit n) z)
     | (Lit n, z) <- ctx.acSDivs
     , v <- case z of T.Add a b -> [a, b]; _ -> [z]
     , q@(T.SDiv (T.SHL (Lit k) y) x) <- [uncast v]
     , signed128 x, signed128 y, k <= 127, n == 2 ^ (2 * k)
     , (T.SHL (Lit k) x, y) `elem` ctx.acSDivs ]
  <> [ ReciprocalProduct w m a b p d den
     | (m, a, b) <- ctx.acScaledMuls
     , T.SDiv (Lit u) x <- [uncast a], T.SDiv (Lit v) y <- [uncast b]
     , signed128 x, signed128 y
     , (Lit w, p) <- ctx.acSDivs, T.SAR (Lit n) prod <- [uncast p]
     , (x, y) `elem` mulPairs prod, n < 255
     , all (\k -> k /= 0 && k < 2 ^ (255 :: Int)) [u, v, w]
     , toInteger u * toInteger v == toInteger w * 2 ^ (n + m)
     , (Lit c, den) <- ctx.acUDivs, c == w
     , (d, prev) <- mulPairs den, minusOne prev == Just d
     , let neg = T.Sub (Lit 0) p
     , d == p || d == neg || d == T.ITE (T.SLT p (Lit 0)) neg p ]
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
    newtonSeed :: Expr EWord -> Int -> Expr EWord -> Maybe (Expr EWord)
    newtonSeed _ 0 r = Just r
    newtonSeed p n (T.SHR (Lit 1) (T.Add a b))
      | a == T.Div p b = newtonSeed p (n - 1) b
      | b == T.Div p a = newtonSeed p (n - 1) a
    newtonSeed _ _ _ = Nothing
    products = bothOrders ctx.acMuls
    scaled = nubOrd (ctx.acScaledMuls <> [(n, y, x) | (n, x, y) <- ctx.acScaledMuls])
    triples = [ (n, x, y, z, v)
              | (n, x, v) <- scaled, T.SAR (Lit m) p <- [uncast v], m == n
              , (y, z) <- mulPairs p, signed128 y, signed128 z ]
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

-- Two signed operands of at most 128 bits multiply without overflow. For
-- n < 255 the scale 2^n is positive as an int256. Comparing floor(x*y/2^n)
-- with x follows the sign of x*(y - 2^n), allowing equality after rounding.
emitLemma enc (SignedScaledMul n x y) = do
  xe <- enc x; ye <- enc y
  scaled <- enc (T.SAR (Lit n) (T.Mul x y))
  let scale = wordAsBV ((2 :: W256) ^ n)
      bound a b = "(ite (= (bvslt" `sp` a `sp` zero <> ") (bvslt" `sp` b `sp` scale <> "))"
               <> " (bvsge" `sp` scaled `sp` a <> ") (bvsle" `sp` scaled `sp` a <> "))"
      -- If the top bits of |x| and |y| are i and j, the magnitude after
      -- shifting is at least floor(2^(i+j) / 2^n), even for negative products.
      leading a = "(clz256" `sp` smtAbsolute a <> ")"
      magnitude = "(bvule (bvadd" `sp` leading scaled `sp` wordAsBV (255 - n)
               <> ") (bvadd" `sp` leading xe `sp` leading ye <> "))"
  pure [ Clause "first factor" [] (bound xe ye), Clause "second factor" [] (bound ye xe)
       , Clause "magnitude" [nonZero x, nonZero y] magnitude ]

-- Provided the sum survives narrowing, x*(y+z) is exact. Rounding the
-- products separately drops at most one carry from the discarded bits.
emitLemma enc (ScaledDistribute n x v y z) = do
  let scaled a = enc (T.SAR (Lit n) (T.Mul x a))
  total <- scaled v; a <- scaled y; b <- scaled z
  pure [ Clause "" [Equal v (T.Add y z)] $
    "(bvule (bvsub" `sp` total `sp` "(bvadd" `sp` a `sp` b <> "))" `sp` one <> ")" ]

-- Each inner shift loses less than one unit. After the outer multiplication
-- the errors are bounded by |x| and |z|. The final shift can add one carry.
emitLemma enc (ScaledAssociate n x yz z xy) = do
  xe <- enc x; ze <- enc z
  a <- enc (T.SAR (Lit n) (T.Mul x yz))
  b <- enc (T.SAR (Lit n) (T.Mul z xy))
  let diff = smtAbsolute ("(bvsub" `sp` a `sp` b <> ")")
      err = "(bvlshr (bvadd" `sp` smtAbsolute xe `sp` smtAbsolute ze <> ")" `sp` wordAsBV n <> ")"
  pure [ Clause "" [Equal yz (uncast yz), Equal xy (uncast xy)] $
    "(bvule" `sp` diff `sp` "(bvadd" `sp` one `sp` err <> "))" ]

-- A product of two signed 128-bit operands fits in a signed word.
emitLemma enc (SignedProduct x y) = do
  xe <- enc x; ye <- enc y; p <- enc (T.Mul x y)
  pure [ Clause "" [nonZero x, nonZero y] $
    "(ite" `sp` smtSameSign xe ye `sp` "(bvsgt" `sp` p `sp` zero <> ") (bvslt" `sp` p `sp` zero <> "))" ]

-- For u = sqrt(p), the seed is in (u/2, u]. Real Newton steps square
-- |r-u|/(r+u), initially at most 1/3. After seven steps the error is
-- at most 2u/(3^128-1) < 1. Until rounding reaches floor(u), monotonicity
-- above u bounds each step by the real iterate. From floor(u) the next
-- step is floor(u) or ceil(u). All sums fit (at most 4u, u <= 2^127).
-- Thus r and p/r both lie between the integer factor magnitudes.
emitLemma enc (NewtonProduct x y seed r) = do
  let p = T.Mul x y
      q = T.Div p r
      start = T.SHL (T.SHR (Lit 1) (T.Sub (Lit 255) (T.CLZ p))) (Lit 1)
  a <- smtAbsolute <$> enc x
  b <- smtAbsolute <$> enc y
  root <- enc (T.ITE (T.LT r q) r q)
  let between l h = "(and (bvule" `sp` l `sp` root <> ") (bvule" `sp` root `sp` h <> "))"
  pure [ Clause "" [nonZero p, atMost (2 ^ (255 :: Int) - 1) p, Equal seed start] $
    "(or" `sp` between a b `sp` between b a <> ")" ]

-- Negation distributes modulo 2^256 provided a narrowing cast kept the negation.
emitLemma enc (NegatedProduct a b x y) = do
  p <- enc (T.Mul a b); original <- enc (T.Mul x y)
  let guards = [ Equal v (T.Sub (Lit 0) u) | (v, u) <- [(a, x), (b, y)], v /= u ]
      rhs = if length guards == 1 then "(bvneg" `sp` original <> ")" else original
  pure [ Clause "" guards $ "(=" `sp` p `sp` rhs <> ")" ]

-- SDIV truncates toward zero. The remainder has the dividend's sign and
-- magnitude below |b|, including a zero remainder for minInt / -1 modulo 2^256.
emitLemma enc (SignedDivMul a b v) = do
  ae <- enc a; be <- enc b; p <- enc (T.Mul b v)
  let magnitude = "(ite (bvslt" `sp` ae `sp` zero <> ") (bvsub" `sp` p `sp` ae <> ") (bvsub" `sp` ae `sp` p <> "))"
  pure [ Clause "" [nonZero b, Equal v (T.SDiv a b)] $
    "(bvult" `sp` magnitude `sp` smtAbsolute be <> ")" ]

-- For q = floor(n/|d|) > 0, floor(n/q) - |d| = floor((n mod |d|)/q).
-- If |d| has k bits and n >= 2^m, then q >= 2^(m-k). The error is below
-- 2^(2k-m), so a nonzero error has at least 2*clz(|d|) + m - 256 leading zeros.
emitLemma enc (DoubleInverse n d v) = do
  de <- enc d; r <- enc (T.SDiv (Lit n) v)
  let a = smtAbsolute de
      b = smtAbsolute r
      diff = "(bvsub" `sp` b `sp` a <> ")"
      slack = wordAsBV (countLeadingZeros n + 1)
      bound = "(or (=" `sp` diff `sp` zero <> ") (bvuge (bvadd (clz256" `sp` diff <> ")" `sp` slack
           <> ") (bvshl (clz256" `sp` a <> ")" `sp` one <> ")))"
  pure [ Clause "" [nonZero d, nonZero v, Equal v (T.SDiv (Lit n) d)] $
    "(and" `sp` smtSameSign de r `sp` "(bvuge" `sp` b `sp` a <> ")" `sp` bound <> ")" ]

-- q = trunc(S*y/x), r = trunc(S*x/y). The exact first ratio lies between
-- q and the next integer away from zero. On either side of zero S^2/z
-- decreases with z, and truncation preserves this order.
emitLemma enc (ReciprocalOrder q r z t) = do
  qe <- enc q; re <- enc r; ze <- enc z; te <- enc t
  let negative a = T.SLT a (Lit 0)
      above = "(ite (bvslt" `sp` qe `sp` zero <> ") (bvsge" `sp` ze `sp` qe <> ") (bvsgt" `sp` ze `sp` qe <> "))"
  pure [ Clause "" [nonZero q, nonZero z, Equal (negative q) (negative z)] $
    "(ite" `sp` above `sp` "(bvsle" `sp` te `sp` re <> ") (bvsge" `sp` te `sp` re <> "))" ]

-- Compare trunc(w/p) and floor(a*b/2^m) with the same exact ratio
-- w*2^n/(x*y), where p=floor(x*y/2^n), a=trunc(u/x), b=trunc(v/y).
-- For d=|p|>=2, rounding the denominator increases the ratio by less
-- than H=w/(d*(d-1)). Truncating the factors moves their product toward
-- zero by less than L=(|a|+|b|+1)/2^m. For positive ratios the difference
-- lies in (-1,H+L+1), for negative ratios in (-L,H+2).
emitLemma enc (ReciprocalProduct w m a b p d den) = do
  ae <- enc a; be <- enc b
  q <- enc (T.SDiv (Lit w) p)
  r <- enc (T.SAR (Lit m) (T.Mul a b))
  h <- enc (T.Div (Lit w) den)
  let l = "(bvlshr (bvadd" `sp` one `sp` "(bvadd" `sp` smtAbsolute ae `sp` smtAbsolute be
       <> "))" `sp` wordAsBV m <> ")"
      upper = "(bvadd" `sp` wordAsBV (2 :: W256) `sp` "(bvadd" `sp` h `sp` l <> "))"
      guards = [Equal v (uncast v) | v <- [a, b, p]] <> [atLeast 2 d, atMost (2 ^ (127 :: Int)) d]
  pure [ Clause "" guards $
    "(and (bvsle (bvsub" `sp` q `sp` r <> ")" `sp` upper <> ") (bvsle (bvsub" `sp` r `sp` q <> ")" `sp` l <> "))" ]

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

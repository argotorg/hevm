{- |
   Module: EVM.SMT.AbstractLemmas
   Description: The catalogue of sound algebraic lemmas for abstract arithmetic.

   Multiplication starts uninterpreted, so the solver does not bit-blast a
   symbolic product during the proof phase; we add only /sound/ algebraic facts
   about @abst_evm_bvmul@/@abst_evm_bvudiv@. Each lemma is a 'Family'
   constructor, a 'schema' clause (its premises and conclusions) and a
   'collectLemmas' clause (its trigger).

   Every schema is proven for all words in @lean/Hevm/AbstractLemmas@: the
   statements there are generated from 'schema', so the two cannot differ. A
   trigger needs no proof. An instance asserts its schema's premises, and drops
   only those that are true by evaluating literals or by 'sameTerm'.
-}
module EVM.SMT.AbstractLemmas
  ( Family(..)
  , Schema(..)
  , Clause(..)
  , Rel(..)
  , RelOp(..)
  , schema
  , LemmaInst(..)
  , collectLemmas
  , lemmaFamily
  , lemmaDivs
  , EmittedClause(..)
  , emitLemma
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Text (Text)
import Data.Text.Lazy.Builder (Builder)

import EVM.SMT.AbstractBase
import EVM.SMT.SMTLIB (sp, wordAsBV)
import EVM.SMT.Types (SMTEntry(..))
import EVM.Types (EType(EWord), Err, W256, Expr, Expr(Lit, Var), Prop(..), internalError)
import EVM.Types qualified as T

data Family
  = Comm                -- ^ a*b = b*a
  | Identity            -- ^ a*0, 0*b, a*1, 1*b
  | DivMulLink          -- ^ (a/b)*b <= a
  | MulMono             -- ^ x<=y => x*z<=y*z
  | DivMono             -- ^ x<=y => x/z<=y/z
  | DivisorMono         -- ^ y1<=y2 => x/y2<=x/y1
  | MulDivBound         -- ^ (x*y)/z <= x or y
  | MulDivExactL        -- ^ (z*y)/z == y
  | MulDivExactR        -- ^ (x*z)/z == x
  | DivModEuclid        -- ^ (a/b)*b + a%b == a
  | MulModCollapse      -- ^ mulmod(a,b,c) bounds and collapse
  | MulModMax           -- ^ mulmod(a,b,2^256-1) == a*b
  | QuotMulMod          -- ^ mulmod(x/y,f,2^256-1) for f<=y
  | QuotMulModSwap      -- ^ mulmod(f,x/y,2^256-1) for f<=y
  | QuotSubMulMod       -- ^ mulmod(x/y-h,f,2^256-1) for h<=x/y, f<=y
  | QuotSubMulModSwap   -- ^ mulmod(f,x/y-h,2^256-1) for h<=x/y, f<=y
  | DivBound            -- ^ a/b <= a
  | ProductBound        -- ^ a product of two uint128
  | RoundTrip           -- ^ ((x*a)/b * b)/a <= x
  | ConstMulMono        -- ^ x<=y => c*x<=c*y
  | ConstCancel         -- ^ (c1*x)/c2 == (c1/c2)*x
  | NestedDiv           -- ^ (a/c1)/c2 == a/(c1*c2)
  | FracReduce          -- ^ (c1*x)/c2 == x/(c2/c1)
  | CeilDivCancel       -- ^ ceilDiv(c1*x,c2) inner divide
  | CeilFracReduce      -- ^ (c1*x-1)/c2 <= x/(c2/c1) <= it + 1
  | RemBound            -- ^ a%b <= a, a%b < b
  | ConstDivBound       -- ^ a<=c*x => a/c<=x, c*x<=a => x<=a/c
  | Telescope           -- ^ (a*b)/c - (a*(b-k))/c == a*(k/c)
  | DivStep             -- ^ (x-k)/z <= x/z <= (x-k)/z + k
  | RemCancel           -- ^ (r + c*q)/c == q for r < c
  deriving (Eq, Ord, Show, Enum, Bounded)

-- | The words a family's clauses hold for: @lits@ stand for literals, @vars@
-- for any expression.
data Schema = Schema
  { lits    :: [Text]
  , vars    :: [Text]
  , clauses :: [Clause]
  }

-- | All the premises together imply all the conclusions.
data Clause = Clause
  { name        :: String
  , premises    :: [Rel]
  , conclusions :: [Rel]
  }

data Rel = Rel RelOp (Expr EWord) (Expr EWord)

data RelOp = Le | Lt | Eq | Ne

-- tighter than (<>) and (:), so that premises need no parentheses
infixl 9 .*, ./, .%
infixl 8 .+, .-
infix 7 .<=, .<, .=, .!=

(.*), (./), (.%), (.+), (.-) :: Expr EWord -> Expr EWord -> Expr EWord
(.*) = T.Mul
(./) = T.Div
(.%) = T.Mod
(.+) = T.Add
(.-) = T.Sub

(.<=), (.<), (.=), (.!=) :: Expr EWord -> Expr EWord -> Rel
(.<=) = Rel Le
(.<) = Rel Lt
(.=) = Rel Eq
(.!=) = Rel Ne

maxWord :: Expr EWord
maxWord = Lit maxBound

-- | A /sufficient/ condition for x*y not to overflow 256 bits: both operands
-- fit in 128 bits. Deliberately cheaper than the exact predicate
-- @extract 511 256 (bvmul (zext x) (zext y)) = 0@, which forces a 512-bit
-- multiply per lemma instance and times out on large operands. The cost is
-- completeness for operands above 2^128 (callers bound operands, e.g.
-- @require(x < 2**128)@).
noOverflow :: Expr EWord -> Expr EWord -> [Rel]
noOverflow x y = [x .<= uint128, y .<= uint128]
  where uint128 = Lit (2 ^ (128 :: Int) - 1)

-- | PROVEN IN LEAN. After any change here, run @test/scripts/lean-export.sh@ and
-- fix the proofs in @lean/Hevm/AbstractLemmas/Proofs.lean@, or CI fails.
schema :: Family -> Schema
schema = \case
  Comm -> Schema [] ["a", "b"] [ Clause "" [] [a .* b .= b .* a] ]

  Identity -> Schema [] ["a", "b"]
    [ Clause "x = 0" [a .= Lit 0] [a .* b .= Lit 0]
    , Clause "y = 0" [b .= Lit 0] [a .* b .= Lit 0]
    , Clause "x = 1" [a .= Lit 1] [a .* b .= b]
    , Clause "y = 1" [b .= Lit 1] [a .* b .= a] ]

  -- links the div and mul abstractions and chains nested divisions
  DivMulLink -> Schema [] ["a", "b"] [ Clause "" [] [a ./ b .* b .<= a] ]

  MulMono -> Schema [] ["x", "y", "z"]
    [ Clause "" (noOverflow x z <> noOverflow y z <> [x .<= y]) [x .* z .<= y .* z] ]

  DivMono -> Schema [] ["x", "y", "z"] [ Clause "" [x .<= y] [x ./ z .<= y ./ z] ]

  DivisorMono -> Schema [] ["y1", "y2", "x"]
    [ Clause "" [y1 .!= Lit 0, y1 .<= y2] [x ./ y2 .<= x ./ y1] ]

  -- a product the goal mentions is a variable of its own, to keep its shared name
  MulDivBound -> Schema [] ["a", "x", "y", "z"]
    [ Clause "y <= z" (a .= x .* y : y .<= z : noOverflow x z) [a ./ z .<= x]
    , Clause "x <= z" (a .= x .* y : x .<= z : noOverflow y z) [a ./ z .<= y] ]

  MulDivExactL -> Schema [] ["a", "y", "z"]
    [ Clause "x = z" (a .= z .* y : z .!= Lit 0 : noOverflow z y) [a ./ z .= y] ]
  MulDivExactR -> Schema [] ["a", "x", "z"]
    [ Clause "y = z" (a .= x .* z : z .!= Lit 0 : noOverflow x z) [a ./ z .= x] ]

  DivModEuclid -> Schema [] ["a", "b"]
    [ Clause "" [b .!= Lit 0] [a ./ b .* b .+ a .% b .= a] ]

  MulModCollapse -> Schema [] ["a", "b", "c"]
    [ Clause "remainder" (c .!= Lit 0 : noOverflow a b) [T.MulMod a b c .= a .* b .% c]
    , Clause "below modulus" [c .!= Lit 0] [T.MulMod a b c .< c]
    , Clause "zero modulus" [c .= Lit 0] [T.MulMod a b c .= Lit 0] ]
  MulModMax -> Schema [] ["a", "b"]
    [ Clause "max modulus" (noOverflow a b) [T.MulMod a b maxWord .= a .* b] ]

  QuotMulMod -> Schema [] ["d", "x", "y", "f"] $ quotient [] d f
  QuotMulModSwap -> Schema [] ["d", "x", "y", "f"] $ quotient [] f d
  QuotSubMulMod -> Schema [] ["d", "x", "y", "f", "h"] $ quotient [h .<= d] (d .- h) f
  QuotSubMulModSwap -> Schema [] ["d", "x", "y", "f", "h"] $ quotient [h .<= d] f (d .- h)

  DivBound -> Schema [] ["a", "b"] [ Clause "" [] [a ./ b .<= a] ]

  ProductBound -> Schema [] ["a", "b"]
    [ Clause "" (noOverflow a b) [a .* b .<= Lit ((2 ^ (128 :: Int) - 1) ^ (2 :: Int))] ]

  -- q and m may be an ITE with d and n as a branch
  RoundTrip -> Schema [] ["e", "a", "x", "b", "q", "d", "m", "n"]
    [ Clause "" (e .= q .* b : d .= m ./ b : n .= x .* a : a .!= Lit 0 : noOverflow x a <> [q .= d, m .= n])
        [e ./ a .<= x] ]

  ConstMulMono -> Schema ["c"] ["x", "y"]
    [ Clause "" [x .<= maxWord ./ c, y .<= maxWord ./ c, x .<= y] [c .* x .<= c .* y] ]

  -- e.g. amount*1e18/1e6
  ConstCancel -> Schema ["c1", "c2"] ["a", "x"]
    [ Clause "" [c1 .% c2 .= Lit 0, a .= c1 .* x, x .<= maxWord ./ c1] [a ./ c2 .= c1 ./ c2 .* x] ]

  -- e.g. x*rate/1e9/1e18 == x*rate/1e27
  NestedDiv -> Schema ["c1", "c2"] ["a"]
    [ Clause "" [c1 .<= maxWord ./ c2] [a ./ c1 ./ c2 .= a ./ (c1 .* c2)] ]

  -- e.g. x*1e6/1e18 == x/1e12
  FracReduce -> Schema ["c1", "c2"] ["a", "x"]
    [ Clause "" [c2 .% c1 .= Lit 0, a .= c1 .* x, x .<= maxWord ./ c1] [a ./ c2 .= x ./ (c2 ./ c1)] ]

  -- the divide inside OpenZeppelin's Math.ceilDiv(c1*x, c2) = (c1*x - 1)/c2 + 1
  CeilDivCancel -> Schema ["c1", "c2"] ["a", "x"]
    [ Clause "" [c2 .!= Lit 0, c1 .% c2 .= Lit 0, a .= c1 .* x .- Lit 1, Lit 1 .<= x, x .<= maxWord ./ c1]
        [a ./ c2 .= c1 ./ c2 .* x .- Lit 1] ]

  -- the mirror of CeilDivCancel, e.g. ceilDiv(x*1e27, 1e30) against x/1000
  CeilFracReduce -> Schema ["c1", "c2"] ["a", "x"]
    [ Clause "" [c2 .!= Lit 0, c2 .% c1 .= Lit 0, a .= c1 .* x .- Lit 1, Lit 1 .<= x, x .<= maxWord ./ c1]
        [a ./ c2 .<= x ./ (c2 ./ c1), x ./ (c2 ./ c1) .<= a ./ c2 .+ Lit 1] ]

  -- e.g. what forge-std's bound() returns stays within its range
  RemBound -> Schema [] ["a", "b"]
    [ Clause "a%b <= a" [] [a .% b .<= a]
    , Clause "a%b < b" [b .!= Lit 0] [a .% b .< b] ]

  -- e.g. a round trip x*1e27/r*r/1e27 against x, where r*(..) <= x*1e27
  ConstDivBound -> Schema ["c"] ["a", "m", "x"]
    [ Clause "a <= c*x" [m .= c .* x, x .<= maxWord ./ c, a .<= m] [a ./ c .<= x]
    , Clause "c*x <= a" [m .= c .* x, x .<= maxWord ./ c, m .<= a] [x .<= a ./ c] ]

  -- the only lemma pinning the exact difference of two abstract products
  -- (value-change accounting, e.g. susds*rate/1e27 - susds)
  Telescope -> Schema ["k", "c"] ["a", "b"]
    [ Clause "" (k .% c .= Lit 0 : noOverflow a b <> [k .<= b])
        [a .* b ./ c .= a .* (b .- k) ./ c .+ k ./ c .* a] ]

  -- with k = 1, a ceilDiv (x - 1)/z + 1 is at least x/z
  DivStep -> Schema ["k"] ["x", "z"]
    [ Clause "lower" [z .!= Lit 0, k .<= x] [(x .- k) ./ z .<= x ./ z]
    , Clause "upper" [z .!= Lit 0, k .<= x] [x ./ z .<= (x .- k) ./ z .+ k] ]

  RemCancel -> Schema ["r", "c"] ["a", "q"]
    [ Clause "" [r .< c, a .= r .+ c .* q, q .<= (maxWord .- r) ./ c] [a ./ c .= q] ]
  where
    -- (x/y - h)*f <= x fits in a word. At the modulus itself its residue is zero.
    quotient bounds u v =
      [ Clause "product = modulus" (d .= x ./ y : bounds <> [f .<= y, u .* v .= maxWord])
          [u .* v .<= x, T.MulMod u v maxWord .= Lit 0]
      , Clause "product < modulus" (d .= x ./ y : bounds <> [f .<= y, u .* v .!= maxWord])
          [u .* v .<= x, T.MulMod u v maxWord .= u .* v] ]
    a = Var "a"; b = Var "b"; c = Var "c"; d = Var "d"; e = Var "e"; f = Var "f"; h = Var "h"
    k = Var "k"; m = Var "m"; n = Var "n"; q = Var "q"; r = Var "r"; x = Var "x"
    y = Var "y"; z = Var "z"; c1 = Var "c1"; c2 = Var "c2"; y1 = Var "y1"; y2 = Var "y2"

-- | A firing of a lemma: what the family's 'lits' and 'vars' stand for.
data LemmaInst = LemmaInst
  { family :: Family
  , lits   :: [W256]
  , vars   :: [Expr EWord]
  }
  deriving (Eq, Ord)

-- | The family's name for reporting which lemmas fired.
lemmaFamily :: LemmaInst -> String
lemmaFamily inst = case inst.family of
  Comm -> "commutativity"
  Identity -> "zero/one identity"
  DivMulLink -> "div-mul link"
  MulMono -> "mul monotonicity"
  DivMono -> "dividend monotonicity"
  DivisorMono -> "divisor monotonicity"
  MulDivBound -> "mulDiv bound"
  MulDivExactL -> "mulDiv cancellation"
  MulDivExactR -> "mulDiv cancellation"
  DivModEuclid -> "div-mod identity"
  MulModCollapse -> "mulmod collapse"
  MulModMax -> "mulmod collapse"
  QuotMulMod -> "quotient mulmod collapse"
  QuotMulModSwap -> "quotient mulmod collapse"
  QuotSubMulMod -> "quotient mulmod collapse"
  QuotSubMulModSwap -> "quotient mulmod collapse"
  DivBound -> "quotient bound"
  ProductBound -> "product bound"
  RoundTrip -> "round-trip bound"
  ConstMulMono -> "const-mul monotonicity"
  ConstCancel -> "const cancellation"
  NestedDiv -> "nested-division collapse"
  FracReduce -> "fraction reduction"
  CeilDivCancel -> "ceilDiv cancellation"
  CeilFracReduce -> "ceilDiv fraction reduction"
  RemBound -> "remainder bound"
  ConstDivBound -> "const-div bound"
  Telescope -> "telescope"
  DivStep -> "dividend step"
  RemCancel -> "remainder cancellation"

-- | Divisions an instance's assertion mentions that are neither in the goal
-- nor in the saturated set.
lemmaDivs :: LemmaInst -> [(Expr EWord, Expr EWord)]
lemmaDivs = \case
  LemmaInst FracReduce [c1, c2] [_, x] -> [(x, Lit (c2 `div` c1))]
  LemmaInst CeilFracReduce [c1, c2] [_, x] -> [(x, Lit (c2 `div` c1))]
  _ -> []

-- | Every lemma instance triggered by the saturated term set, in emission
-- order.
collectLemmas :: AbstractCtx -> [LemmaInst]
collectLemmas ctx =
     -- commutativity + 0/1 identities over every product
     [ inst Comm [a, b]      | (a, b) <- ctx.acMuls ]
  <> [ inst Identity [a, b]  | (a, b) <- ctx.acMuls ]
     -- the div<->mul link, one per division
  <> [ inst DivMulLink [a, b] | (a, b) <- ctx.acUDivs ]
     -- monotonicities over shared-operand pairs
  <> [ inst MulMono [x, y, z] | (x, y, z) <- sharedPairs (bothOrders (ctx.acMuls)) ]
  <> [ inst DivMono [x, y, z] | (x, y, z) <- sharedPairs (ctx.acUDivs) ]
  <> [ inst DivisorMono [y1, y2, x] | (y1, y2, x) <- divisorPairs (ctx.acUDivs) ]
     -- product-over-divisor bound, for divisions whose dividend is a product
  <> [ inst MulDivBound [a, x, y, b] | (a, b) <- ctx.acUDivs, Just (x, y) <- [asMul a] ]
     -- exact cancellation when the divisor is one of the product's own factors
  <> concat [ [ inst MulDivExactR [a, x, b] | y == b ] <> [ inst MulDivExactL [a, y, b] | x == b ]
            | (a, b) <- ctx.acUDivs, Just (x, y) <- [asMul a] ]
     -- link matching quotient and remainder terms
  <> [ inst DivModEuclid [a, b] | (a, b) <- ctx.acUDivs, (a', b') <- ctx.acUMods, a == a', b == b' ]
     -- mulmod bounds and collapse, one per mulmod term
  <> concat [ inst MulModCollapse [a, b, c] : [ inst MulModMax [a, b] | c == maxWord ]
            | (a, b, c) <- ctx.acMulMods ]
  <> [ inst DivBound [a, b] | (a, b) <- ctx.acUDivs ]
  <> [ inst ProductBound [a, b] | (a, b) <- ctx.acMuls ]
     -- a quotient multiplied back by its divisor, or by a factor bounded by a
     -- fixed scale
  <> nubOrd [ i
            | (a, b, Lit m) <- ctx.acMulMods, m == maxBound
            , (q, f, plain, less) <- [ (a, b, QuotMulMod, QuotSubMulMod)
                                     , (b, a, QuotMulModSwap, QuotSubMulModSwap) ]
            , (y, i) <- case q of
                d@(T.Div x y) -> [(y, inst plain [d, x, y, f])]
                T.Sub d@(T.Div x y) h -> [(y, inst less [d, x, y, f, h])]
                _ -> []
            , f == y || isLit y ]
     -- direct cross-divisor round trips matched on the nested shape
  <> nubOrd [ inst RoundTrip [e, a, x, b, q, d, m, n]
            | (e, a) <- ctx.acUDivs
            , (q, b) <- mulPairs e
            , d@(T.Div m b') <- unIte q, b == b'
            , n <- unIte m
            , (x, a') <- mulPairs n, a == a' ]
     -- const-mul monotonicity over const-products sharing the same constant
  <> [ LemmaInst ConstMulMono [c] [x, y]
     | (c, x) <- ctx.acConstMuls, (c', y) <- ctx.acConstMuls, c == c', x /= y ]
     -- constant cancellation / fraction reduction over constant divisions
  <> [ LemmaInst ConstCancel [c1, c2] [a, x]
     | (a, b) <- ctx.acUDivs, Just (c1, x) <- [asConstMul a]
     , Lit c2 <- [b], c2 /= 0, c1 `mod` c2 == 0 ]
  <> [ LemmaInst NestedDiv [c1, c2] [a]
     | (T.Div a (Lit c1), Lit c2) <- ctx.acUDivs
     , c1 /= 0, c2 /= 0, toInteger c1 * toInteger c2 < 2 ^ (256 :: Int) ]
  <> [ LemmaInst FracReduce [c1, c2] [a, x]
     | (a, b) <- ctx.acUDivs, Just (c1, x) <- [asConstMul a]
     , Lit c2 <- [b], c2 /= 0, c1 /= 0, c2 `mod` c1 == 0, c2 /= c1 ]
  <> [ LemmaInst CeilDivCancel [c1, c2] [a, x]
     | (a, b) <- ctx.acUDivs, Just p <- [minusOne a]
     , Just (c1, x) <- [asConstMul p]
     , Lit c2 <- [b], c2 /= 0, c1 `mod` c2 == 0 ]
  <> [ LemmaInst CeilFracReduce [c1, c2] [a, x]
     | (a, b) <- ctx.acUDivs, Just p <- [minusOne a]
     , Just (c1, x) <- [asConstMul p]
     , Lit c2 <- [b], c2 /= 0, c2 `mod` c1 == 0, c2 /= c1 ]
  <> [ inst RemBound [a, b] | (a, b) <- ctx.acUMods ]
     -- a division by c next to a product by the same c
  <> nubOrd [ LemmaInst ConstDivBound [c] [a, T.Mul (Lit c) x, x]
            | (a, Lit c) <- ctx.acUDivs, (c', x) <- ctx.acConstMuls, c == c' ]
     -- scaled-product telescoping (the only cross-product lemma)
  <> nubOrd [ LemmaInst Telescope [k, c] [a, b]
            | (sd, Lit c) <- ctx.acUDivs, c /= 0
            , Just (f1, f2) <- [asMul sd]
            , (a, T.Sub b (Lit k)) <- [(f1, f2), (f2, f1)]
            , k /= 0, k `mod` c == 0
            , any (`elem` ctx.acUDivs) [ (T.Mul a b, Lit c), (T.Mul b a, Lit c) ] ]
     -- dividends a literal apart over one divisor, as ceilDiv's (a - 1)/b next to a/b
  <> nubOrd [ LemmaInst DivStep [k] [x, z]
            | (T.Sub x (Lit k), z) <- ctx.acUDivs, k /= 0, (x, z) `elem` ctx.acUDivs ]
     -- a multiple of the divisor plus less than it, as a ceilDiv(c*q, c) after simplification
  <> [ LemmaInst RemCancel [r, c] [a, q]
     | (a@(T.Add (Lit r) p), Lit c) <- ctx.acUDivs, Just (c', q) <- [asConstMul p]
     , c == c', r < c ]
  where
    inst fam = LemmaInst fam []
    isLit = \case Lit _ -> True; _ -> False

-- | An instance of a clause, with the premises its assertion keeps.
data EmittedClause = EmittedClause
  { label     :: String
  , premises  :: [Prop]
  , assertion :: SMTEntry
  }

emitLemma :: Enc -> LemmaInst -> Err [EmittedClause]
emitLemma enc inst = do
  encoded <- mapM (\e -> Term e <$> enc e) inst.vars
  let s = schema inst.family
      env = Map.fromList (args s.lits (Known <$> inst.lits) <> args s.vars encoded)
  pure $ mapMaybe (emitClause (lemmaFamily inst) env) s.clauses
  where
    args names xs
      | length names == length xs = zip names xs
      | otherwise = internalError $ "wrong number of lemma arguments: " <> show inst.family

-- | Nothing if a premise is false for the instance's literals.
emitClause :: String -> Map.Map Text Term -> Clause -> Maybe EmittedClause
emitClause fam env clause
  | Just False `elem` fmap known ps = Nothing
  | otherwise = Just EmittedClause
      { label = fam <> (if null clause.name then "" else ": " <> clause.name)
      , premises = [ relProp op (termExpr a) (termExpr b) | (op, a, b) <- open ]
      , assertion = SMTCommand $ "(assert" `sp` implied (rel <$> open) <> ")"
      }
  where
    ps = instantiate <$> clause.premises
    open = [ p | p <- ps, known p /= Just True ]
    instantiate (Rel op a b) = (op, term env a, term env b)
    implied [] = conclusion
    implied qs = "(=>" `sp` conj qs `sp` conclusion <> ")"
    conclusion = conj (rel . instantiate <$> clause.conclusions)
    conj = \case
      [q] -> q
      qs -> "(and" <> foldMap (" " <>) qs <> ")"
    rel (op, a, b) = "(" <> relSMT op `sp` termSMT a `sp` termSMT b <> ")"

    known (op, Known a, Known b) = Just (holds op a b)
    known (Eq, a, b) | sameTerm (termExpr a) (termExpr b) = Just True
    known (Le, a, b) | termExpr a == termExpr b = Just True
    known _ = Nothing

    holds :: RelOp -> W256 -> W256 -> Bool
    holds = \case Le -> (<=); Lt -> (<); Eq -> (==); Ne -> (/=)
    relSMT = \case Le -> "bvule"; Lt -> "bvult"; Eq -> "="; Ne -> "distinct"
    relProp = \case Le -> PLEq; Lt -> PLT; Eq -> PEq; Ne -> \a b -> PNeg (PEq a b)

-- | An instantiated schema term: a value computed from the schema's literals,
-- or an expression with its encoding.
data Term = Known W256 | Term (Expr EWord) Builder

termExpr :: Term -> Expr EWord
termExpr = \case
  Known w -> Lit w
  Term e _ -> e

termSMT :: Term -> Builder
termSMT = \case
  Known w -> wordAsBV w
  Term _ b -> b

term :: Map.Map Text Term -> Expr EWord -> Term
term env = \case
  Lit w -> Known w
  Var v -> fromMaybe (internalError $ "unbound lemma variable: " <> show v) (Map.lookup v env)
  T.Add a b -> op T.Add (+) (native "bvadd") a b
  T.Sub a b -> op T.Sub (-) (native "bvsub") a b
  T.Mul a b -> case (term env a, term env b) of
    (Known 1, y) -> y
    (x, y) -> apply T.Mul (*) (\u v -> mulSMT (termExpr u, termSMT u) (termExpr v, termSMT v)) x y
  T.Div a b -> op T.Div (orZero div) (\u v -> udivSMT (termSMT u) (termSMT v)) a b
  T.Mod a b -> op T.Mod (orZero mod) (native (abstFnName IsUMod)) a b
  T.MulMod a b c ->
    let (x, y, z) = (term env a, term env b, term env c)
    in Term (T.MulMod (termExpr x) (termExpr y) (termExpr z)) (mulModSMT (termSMT x) (termSMT y) (termSMT z))
  e -> internalError $ "unexpected term in a lemma: " <> show e
  where
    op con conc smt a b = apply con conc smt (term env a) (term env b)
    apply con conc smt x y = case (x, y) of
      (Known u, Known v) -> Known (conc u v)
      _ -> Term (con (termExpr x) (termExpr y)) (smt x y)
    native fn u v = "(" <> fn `sp` termSMT u `sp` termSMT v <> ")"
    orZero f u v = if v == 0 then 0 else f u v

-- | Equal up to commuted sums and products, and @x - k@ against @x + (-k)@,
-- looking no deeper than the terms the schemas spell out.
sameTerm :: Expr EWord -> Expr EWord -> Bool
sameTerm = go (2 :: Int)
  where
    go n x y = x == y || (n > 0 && case (negated x, negated y) of
      (T.Mul a b, T.Mul c d) -> commuted (n - 1) a b c d
      (T.Add a b, T.Add c d) -> commuted (n - 1) a b c d
      _ -> False)
    commuted n a b c d = (go n a c && go n b d) || (go n a d && go n b c)
    negated = \case
      T.Sub a (Lit k) -> T.Add (Lit (negate k)) a
      e -> e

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

-- | Candidate branches; the premises tie a match to the original ITE.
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

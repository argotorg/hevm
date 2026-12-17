{- |
   Module: EVM.SMT.AbstractBase
   Description: Shared vocabulary for the abstract arithmetic encoding.

   Base layer for 'EVM.SMT.AbstractLemmas' (the lemma catalogue) and
   'EVM.SMT.ArithEncoding' (orchestration + div/mod ground truth): the div/mod
   taxonomy, term collectors/matchers, signed-reconstruction helpers, and the
   term /saturation/ ('saturate') that closes the set of div/mul terms the
   lemmas range over. Lives below both so neither needs to import the other for
   these definitions.
-}
module EVM.SMT.AbstractBase
  ( Enc
  , divModAbstractDecls
    -- * Div/mod taxonomy
  , DivModKind(..)
  , DivModOp
  , isDiv
  , isSigned
  , abstFnName
  , concFnName
  , abstMulFnName
    -- * Collectors and shape matchers
  , collectFrom
  , collectDivMods
  , collectMuls
  , collectMulMods
  , collectConstMuls
  , asMul
  , asConstMul
  , isAbstractMul
  , signed128
  , mulSMT
  , mulModSMT
  , concreteMulModSMT
  , udivSMT
    -- * Signed reconstruction helpers
  , smtZeroGuard
  , smtAbsolute
  , smtSameSign
  , signedFromUnsignedDiv
  , signedFromUnsignedMod
    -- * Abstract-term saturation
  , AbstractCtx(..)
  , saturate
    -- * Term sharing
  , shareTerms
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.Either (partitionEithers)
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Monoid (Sum(..))
import Data.Text qualified as TS
import Data.Text.Lazy.Builder

import EVM.SMT.SMTLIB (sp, zero)
import EVM.SMT.Types
import EVM.Traversals
import EVM.Types (Prop(..), EType(EWord), Err, W256, Expr, Expr(Lit))
import EVM.Types qualified as T

-- | The expression-to-SMT encoder threaded through every emitter.
type Enc = Expr EWord -> Err Builder

-- | Uninterpreted-function declarations standing in for div/mod/mul. They are
-- equated to the native ops only when re-checking a satisfiable query. Built
-- from the name tables, so a new 'DivModKind' cannot be left undeclared.
divModAbstractDecls :: [SMTEntry]
divModAbstractDecls =
  [SMTComment "abstract division/modulo/multiplication (uninterpreted functions)"]
    <> fmap declareBinOp (fmap abstFnName [minBound ..] <> [abstMulFnName])
    <> [SMTCommand $ "(declare-fun" `sp` abstMulModFnName
          `sp` "((_ BitVec 256) (_ BitVec 256) (_ BitVec 256)) (_ BitVec 256))"]
  where
    declareBinOp fn = SMTCommand $
      "(declare-fun" `sp` fn `sp` "((_ BitVec 256) (_ BitVec 256)) (_ BitVec 256))"

data DivModKind = IsSDiv | IsSMod | IsUDiv | IsUMod
  deriving (Eq, Ord, Enum, Bounded)

type DivModOp = (DivModKind, Expr EWord, Expr EWord)

isDiv :: DivModKind -> Bool
isDiv IsSDiv = True
isDiv IsUDiv = True
isDiv _      = False

isSigned :: DivModKind -> Bool
isSigned IsSDiv = True
isSigned IsSMod = True
isSigned _      = False

-- | Name of the uninterpreted function standing in for symbolic*symbolic
-- multiplication. Products with a literal factor stay native.
abstMulFnName :: Builder
abstMulFnName = "abst_evm_bvmul"

abstMulModFnName :: Builder
abstMulModFnName = "abst_evm_mulmod"

-- | Name of the uninterpreted function standing in for this op.
abstFnName :: DivModKind -> Builder
abstFnName IsSDiv = "abst_evm_bvsdiv"
abstFnName IsSMod = "abst_evm_bvsrem"
abstFnName IsUDiv = "abst_evm_bvudiv"
abstFnName IsUMod = "abst_evm_bvurem"

-- | Name of the concrete SMT-LIB op refined against in phase two.
concFnName :: DivModKind -> Builder
concFnName IsSDiv = "bvsdiv"
concFnName IsSMod = "bvsrem"
concFnName IsUDiv = "bvudiv"
concFnName IsUMod = "bvurem"

-- | Every occurrence of a term family in the props, de-duplicated.
collectFrom :: Ord b => (forall a. Expr a -> [b]) -> [Prop] -> [b]
collectFrom collect = nubOrd . concatMap (foldPropOnce collect [])

collectDivMods :: Expr a -> [DivModOp]
collectDivMods = \case
  T.SDiv a b -> [(IsSDiv, a, b)]
  T.SMod a b -> [(IsSMod, a, b)]
  T.Div  a b -> [(IsUDiv, a, b)]
  T.Mod  a b -> [(IsUMod, a, b)]
  _          -> []

collectMuls :: Expr a -> [(Expr EWord, Expr EWord)]
collectMuls = maybe [] pure . asMul

signed128 :: Expr EWord -> Bool
signed128 (T.SEx (Lit i) _) = i < 16
signed128 _ = False

collectMulMods :: Expr a -> [(Expr EWord, Expr EWord, Expr EWord)]
collectMulMods = \case
  T.MulMod a b c -> [(a, b, c)]
  _ -> []

collectConstMuls :: Expr a -> [(W256, Expr EWord)]
collectConstMuls = maybe [] pure . asConstMul

-- | An abstracted symbolic*symbolic product. Products with a concrete factor
-- are handled natively, so only genuinely symbolic products are abstracted.
asMul :: Expr a -> Maybe (Expr EWord, Expr EWord)
asMul (T.Mul x y) | notLit x, notLit y = Just (x, y)
asMul _ = Nothing

-- | A product by a non-trivial literal constant: c*x (excluding 0, 1).
-- These stay native @bvmul@; the const-mul lemmas range over them.
asConstMul :: Expr a -> Maybe (W256, Expr EWord)
asConstMul (T.Mul (Lit c) x) | notLit x, c /= 0, c /= 1 = Just (c, x)
-- with simplification off, the literal need not be the first operand
asConstMul (T.Mul x (Lit c)) | notLit x, c /= 0, c /= 1 = Just (c, x)
asConstMul _ = Nothing

notLit :: Expr a -> Bool
notLit (Lit _) = False
notLit _       = True

-- | Whether 'exprToSMTWith' abstracts this product, i.e. whether both factors
-- are genuinely symbolic.
isAbstractMul :: Expr EWord -> Expr EWord -> Bool
isAbstractMul a b = notLit a && notLit b

-- | Render a product exactly as the goal encoder renders it. A lemma that
-- picks the other function constrains an application the goal never mentions,
-- so it is dead weight at best.
mulSMT :: (Expr EWord, Builder) -> (Expr EWord, Builder) -> Builder
mulSMT (a, aenc) (b, benc) =
  "(" <> fn `sp` aenc `sp` benc <> ")"
  where fn = if isAbstractMul a b then abstMulFnName else "bvmul"

mulModSMT :: Builder -> Builder -> Builder -> Builder
mulModSMT a b c = "(" <> abstMulModFnName `sp` a `sp` b `sp` c <> ")"

-- MULMOD keeps the full 512-bit product before taking the remainder.
concreteMulModSMT :: Builder -> Builder -> Builder -> Builder
concreteMulModSMT a b c = smtZeroGuard c $
  "((_ extract 255 0) (bvurem (bvmul" `sp` extend a `sp` extend b <> ")" `sp` extend c <> "))"
  where extend x = "((_ zero_extend 256)" `sp` x <> ")"

-- | Render an unsigned division. Unlike a product it is abstracted whatever
-- its operands are, so there is no encoder choice to mirror; this only keeps
-- the function name in one place. Takes the operands already rendered, since
-- lemmas nest divisions.
udivSMT :: Builder -> Builder -> Builder
udivSMT aenc benc = "(" <> abstFnName IsUDiv `sp` aenc `sp` benc <> ")"

-- | (ite (= divisor 0) 0 result) — the EVM's x/0 = 0 convention.
smtZeroGuard :: Builder -> Builder -> Builder
smtZeroGuard divisor nonZeroResult =
  "(ite (=" `sp` divisor `sp` zero <> ")" `sp` zero `sp` nonZeroResult <> ")"

smtAbsolute :: Builder -> Builder
smtAbsolute x = "(ite (bvsge" `sp` x `sp` zero <> ")" `sp` x `sp` "(bvsub" `sp` zero `sp` x <> "))"

smtNeg :: Builder -> Builder
smtNeg x = "(bvsub" `sp` zero `sp` x <> ")"

smtSameSign :: Builder -> Builder -> Builder
smtSameSign a b = "(=" `sp` "(bvslt" `sp` a `sp` zero <> ")" `sp` "(bvslt" `sp` b `sp` zero <> "))"

smtIsNonNeg :: Builder -> Builder
smtIsNonNeg x = "(bvsge" `sp` x `sp` zero <> ")"

-- | sdiv(a,b) = ITE(b = 0,              0,
--               ITE(sign(a) = sign(b),  udiv(|a|,|b|),
--                                      -udiv(|a|,|b|)))
signedFromUnsignedDiv :: Builder -> Builder -> Builder -> Builder
signedFromUnsignedDiv aenc benc udivResult =
  smtZeroGuard benc $
  "(ite" `sp` (smtSameSign aenc benc) `sp`
    udivResult `sp` (smtNeg udivResult) <> ")"

-- | smod(a,b) = ITE(b = 0,   0,
--               ITE(a ≥ 0,   urem(|a|,|b|),
--                           -urem(|a|,|b|)))
signedFromUnsignedMod :: Builder -> Builder -> Builder -> Builder
signedFromUnsignedMod aenc benc uremResult =
  smtZeroGuard benc $
  "(ite" `sp` (smtIsNonNeg aenc) `sp`
    uremResult `sp` (smtNeg uremResult) <> ")"

-- | The saturated set of abstract arithmetic terms a property mentions, built
-- once by 'saturate'; the lemma catalogue ranges over these fields.
data AbstractCtx = AbstractCtx
  { acUDivs     :: [(Expr EWord, Expr EWord)]
    -- ^ Unsigned divisions, including the synthetic ones added by 'saturate'.
  , acSDivs     :: [(Expr EWord, Expr EWord)]
    -- ^ Signed divisions occurring in the query.
  , acDivMinima :: [(Expr EWord, Expr EWord, Expr EWord)]
    -- ^ Unsigned min(r, p/r), its dividend p and divisor r.
  , acSignedBounds :: [(Expr EWord, W256)]
    -- ^ Comparisons of signed operands with constants.
  , acMuls      :: [(Expr EWord, Expr EWord)]
    -- ^ Symbolic*symbolic products, including the div-mul link products.
  , acScaledMuls :: [(W256, Expr EWord, Expr EWord)]
    -- ^ Arithmetic right shifts of products of two sign-extended operands.
  , acConstMuls :: [(W256, Expr EWord)]
    -- ^ Products @c*x@ by a non-trivial literal constant.
  , acUMods     :: [(Expr EWord, Expr EWord)]
    -- ^ Unsigned remainders in the properties.
  , acMulMods   :: [(Expr EWord, Expr EWord, Expr EWord)]
    -- ^ Full-precision modular products in the properties.
  }

-- | Close the set of div/mul terms the lemmas range over. Beyond the raw terms
-- a prop mentions, three synthetic families are added so single-level lemmas
-- can bridge multi-level code (SOUND — each synthetic term is an exact EVM
-- operation some lemma then equates to its closed form):
--
--   * /synthetic divisions/: when a product @a*b@ reuses a factor that is a
--     divisor elsewhere, add @(a*b)/factor@ — lets mulDiv-bound and
--     div-monotonicity bridge cross-divisor round-trips.
--   * /nested-division collapse/: @(A/c1)/c2@ also contributes @A/(c1*c2)@, so
--     single-divide lemmas match code that splits precision across two divides.
--   * /div-mul link products/: every division @a/b@ contributes the product
--     @(a/b)*b@ that the link lemma bounds by @a@. Only the abstract ones are
--     collected here; the link lemma itself ranges over 'acUDivs' and so still
--     fires for a literal divisor, emitting a native @bvmul@.
saturate :: [Prop] -> AbstractCtx
saturate props =
  let divMods = collectFrom collectDivMods props
      udivs = [ (a, b) | (IsUDiv, a, b) <- divMods ]
      umods = [ (a, b) | (IsUMod, a, b) <- divMods ]
      (muls, scaledMuls) = partitionEithers (collectFrom products props)
      mulMods = collectFrom collectMulMods props
      constMuls = collectFrom collectConstMuls props
      divisors  = nubOrd [ b | (_, b) <- udivs ]
      synthDivs = nubOrd $ [ (T.Mul a b, b) | (a, b) <- muls, b `elem` divisors ]
                        <> [ (T.Mul a b, a) | (a, b) <- muls, a `elem` divisors ]
                        -- Constant products need the same cancellation bridge.
                        <> [ (T.Mul (Lit c) x, Lit c) | (c, x) <- constMuls, Lit c `elem` divisors ]
      collapsedDivs = nubOrd
        [ (innerA, Lit (c1 * c2))
        | (a, b) <- udivs <> synthDivs, Lit c2 <- [b]
        , T.Div innerA (Lit c1) <- [a]
        , c1 /= 0, c2 /= 0, toInteger c1 * toInteger c2 < 2 ^ (256 :: Int) ]
      udivsAll  = nubOrd (udivs <> synthDivs <> collapsedDivs)
      -- a link product over a literal divisor is a native bvmul in the goal, so
      -- it must not enter the families that range over abstract products
      linkMuls  = [ (q, b) | (a, b) <- udivsAll, let q = T.Div a b, isAbstractMul q b ]
      allMuls   = nubOrd (muls <> linkMuls)
  in AbstractCtx
    { acUDivs = udivsAll, acMuls = allMuls, acConstMuls = constMuls
    , acSDivs = [ (a, b) | (IsSDiv, a, b) <- divMods ]
    , acDivMinima = collectFrom minima props
    , acSignedBounds = collectFrom bounds props
    , acUMods = umods, acMulMods = mulMods, acScaledMuls = scaledMuls
    }
  where
    minima :: Expr a -> [(Expr EWord, Expr EWord, Expr EWord)]
    minima e@(T.ITE (T.LT x y) a b@(T.Div p r)) | x == a, y == b, a == r = [(e, p, r)]
    minima _ = []
    bounds :: Expr a -> [(Expr EWord, W256)]
    bounds (T.SLT x (Lit c)) | signed128 x = [(x, c)]
    bounds (T.SLT (Lit c) x) | signed128 x = [(x, c)]
    bounds _ = []
    products :: Expr a -> [Either (Expr EWord, Expr EWord) (W256, Expr EWord, Expr EWord)]
    products (T.SAR (Lit n) (T.Mul x y))
      | signed128 x, signed128 y, n < 255 = [Right (n, x, y)]
    products e = map Left (collectMuls e)

-- | Names for the arithmetic terms of the props, smallest first, each defined
-- over the names of the terms inside it. The lemmas mention an operand many
-- times over; encoding it through the returned substitution makes each mention
-- a name rather than the whole term, which would otherwise be repeated at
-- every level of nesting.
shareTerms :: [Prop] -> (Expr EWord -> Expr EWord, [(TS.Text, Expr EWord)])
shareTerms props = (mapExpr (named table), reverse defs)
  where
    terms = List.sortOn termSize (collectFrom arithTerm props)
    (table, defs) = List.foldl' define (mempty, []) (zip [0 :: Int ..] terms)
    define (tbl, ds) (i, term) =
      let name = "arith_term_" <> TS.pack (show i)
          -- the term is not in the table yet, so only what is inside it is named
          body = mapExpr (named tbl) term
      in (Map.insert body name tbl, (name, body) : ds)

    termSize :: Expr EWord -> Int
    termSize = getSum . foldExpr (const (Sum 1)) mempty

    arithTerm :: Expr a -> [Expr EWord]
    arithTerm e = case e of
      T.Mul{}  -> [e]
      T.MulMod{} -> [e]
      -- Conditional operands can be shared at every level of a normalization.
      T.ITE{} -> [e]
      -- The division lemmas repeat the divisor, which can itself be
      -- a large conditional or the previous step of an iteration.
      T.Div _ (Lit _) -> [e]
      T.Div _ (T.Var _) -> [e]
      T.Div _ d -> [e, d]
      T.SDiv{} -> [e]
      T.Mod{}  -> [e]
      T.SMod{} -> [e]
      _        -> []

    named :: Map.Map (Expr EWord) TS.Text -> Expr a -> Expr a
    named tbl e = case T.exprType e of
      T.WordRep -> maybe e T.Var (Map.lookup e tbl)
      _ -> e

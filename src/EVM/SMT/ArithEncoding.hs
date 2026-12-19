{- | Abstract arithmetic encoding for two-phase SMT solving.

   Orchestration layer. The shared vocabulary (primitives, collectors,
   'saturate') lives in "EVM.SMT.AbstractBase"; the multiplication lemma
   catalogue lives in "EVM.SMT.AbstractLemmas". This module wires them together
   ('mulEncoding') and holds the /ground-truth/ encodings that equate the
   abstract functions with the native ops.
-}
module EVM.SMT.ArithEncoding
  ( divModGroundTruth
  , mulGroundTruth
  , mulModGroundTruth
  , saturatedGroundTruth
  , divModEncoding
  , divModAbstractDecls
  , mulEncoding
  ) where

import Data.Bits (countTrailingZeros)
import Data.Containers.ListUtils (nubOrd)
import Data.List (sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Ratio ((%))
import Data.Text.Lazy.Builder (Builder, fromString)

import EVM.Expr qualified as Expr
import EVM.SMT.AbstractBase
import EVM.SMT.AbstractLemmas (Clause(..), collectLemmas, emitLemma, lemmaFamily, lemmaDivs, lemmaMuls, clauseLabel, premiseProp, productRange, renderClause)
import EVM.SMT.SMTLIB (sp, zero, wordAsBV)
import EVM.SMT.Types
import EVM.Types (Prop, EType(EWord), Err, W256, Expr, Expr(Lit), Expr(SHL))
import EVM.Types qualified as T

-- | Lemmas for the initial abstract-multiplication phase. We add only the sound
-- algebraic facts catalogued in
-- "EVM.SMT.AbstractLemmas". 'saturate' closes the term set the lemmas range
-- over; 'collectLemmas' picks the instances; 'emitLemma' gives each its clauses.
-- Also returns the family of every instance and the premises of every clause,
-- for reporting.
mulEncoding :: Enc -> [Prop] -> Err ([String], [(String, [Prop])], [SMTEntry])
mulEncoding enc props = do
  let insts = collectLemmas (saturate props)
  clauses <- concat <$> mapM (\i -> fmap (\c -> (i, c)) <$> emitLemma enc i) insts
  lemmas <- mapM (renderClause enc . snd) clauses
  pure ( fmap lemmaFamily insts
       , [ (clauseLabel i c, fmap premiseProp c.premises) | (i, c) <- clauses ]
       , if null lemmas then [] else SMTComment "multiplication abstraction lemmas" : lemmas )

-- | The variables an op introduces, named from its index. 'mkCongruenceLinks'
-- refers to the same ones, so both derive them here rather than agreeing by
-- accident.
absoluteAName, absoluteBName :: Int -> Builder
absoluteAName idx = fromString $ "absolute_a" <> show idx
absoluteBName idx = fromString $ "absolute_b" <> show idx

-- | The op's result as an unsigned quotient/remainder of the magnitudes.
resultName :: DivModKind -> Int -> Builder
resultName kind idx = fromString $ (if isDiv kind then "udiv" else "urem") <> "_" <> show idx

-- | Declare the magnitude variables and the unsigned result variable for an
-- op. For signed ops the magnitudes are the absolute values |a|, |b|; for
-- unsigned ops the operands are already non-negative, so the magnitude is the
-- operand itself (|x| = x).
declareAbsolute :: Enc -> Int -> DivModOp -> Err [SMTEntry]
declareAbsolute enc idx (kind, a, b) = do
  aenc <- enc a
  benc <- enc b
  let magnitude x = if isSigned kind then smtAbsolute x else x
      declareConst n = SMTCommand $ "(declare-const" `sp` n `sp` "(_ BitVec 256))"
  pure [ declareConst (absoluteAName idx)
       , declareConst (absoluteBName idx)
       , declareConst (resultName kind idx)
       , SMTCommand $ "(assert (=" `sp` absoluteAName idx `sp` magnitude aenc <> "))"
       , SMTCommand $ "(assert (=" `sp` absoluteBName idx `sp` magnitude benc <> "))"
       ]

-- | Assert "abstract div/mod(a,b)" = result derived from the unsigned result
-- variable. Signed ops reconstruct the sign from |a|/|b|; unsigned ops need
-- only the EVM divide-by-zero guard, since the unsigned result is the answer.
assertAbstEqResult :: Enc -> Builder -> DivModOp -> Err SMTEntry
assertAbstEqResult enc unsignedResult (kind, a, b) = do
  aenc <- enc a
  benc <- enc b
  let abstract = "(" <> abstFnName kind `sp` aenc `sp` benc <> ")"
      concrete = case kind of
        IsSDiv -> signedFromUnsignedDiv aenc benc unsignedResult
        IsSMod -> signedFromUnsignedMod aenc benc unsignedResult
        IsUDiv -> smtZeroGuard benc unsignedResult
        IsUMod -> smtZeroGuard benc unsignedResult
  pure $ SMTCommand $ "(assert (=" `sp` abstract `sp` concrete <> "))"

-- | Ground-truth axioms: for each div/mod op, assert that the abstract
-- uninterpreted function equals the native one,
-- e.g. (assert (= (abst_evm_bvsdiv a b) (ite (= b 0) 0 (bvsdiv a b))))
divModGroundTruth :: Enc -> [Prop] -> Err [SMTEntry]
divModGroundTruth enc props = divModTruthFor enc (collectFrom collectDivMods props)

divModTruthFor :: Enc -> [DivModOp] -> Err [SMTEntry]
divModTruthFor enc allDivMods = do
  if null allDivMods then pure []
  else do
    axioms <- mapM mkGroundTruthAxiom allDivMods
    pure $ (SMTComment "division/modulo ground-truth refinement") : axioms
  where
    mkGroundTruthAxiom :: DivModOp -> Err SMTEntry
    mkGroundTruthAxiom (kind, a, b) = do
      aenc <- enc a
      benc <- enc b
      let abstract = "(" <> abstFnName kind `sp` aenc `sp` benc <> ")"
          native   = "(" <> concFnName kind `sp` aenc `sp` benc <> ")"
          -- EVM defines every division/modulo by zero as zero, whereas the
          -- corresponding native SMT-LIB operations return other values.
          concrete = smtZeroGuard benc native
      pure $ SMTCommand $ "(assert (=" `sp` abstract `sp` concrete <> "))"

-- | Equate every abstract multiplication in the properties with native
-- bit-vector multiplication.
mulGroundTruth :: Enc -> [Prop] -> Err [SMTEntry]
mulGroundTruth enc props = mulTruthFor enc (collectFrom collectMuls props)

-- | Refine MULMOD with its full-precision EVM semantics.
mulModGroundTruth :: Enc -> [Prop] -> Err [SMTEntry]
mulModGroundTruth enc props = mapM truth (collectFrom collectMulMods props)
  where
    truth (a, b, c) = do
      ae <- enc a; be <- enc b; ce <- enc c
      pure $ SMTCommand $ "(assert (=" `sp` mulModSMT ae be ce
        `sp` concreteMulModSMT ae be ce <> "))"

-- | Ground truth for every abstract term the lemmas mention, not only the
-- goal's. The refinement leaves the synthesized terms uninterpreted, which is
-- enough to decide the goal but hides a false lemma about them; asserting this
-- instead makes any false lemma instance a contradiction.
saturatedGroundTruth :: Enc -> [Prop] -> Err [SMTEntry]
saturatedGroundTruth enc props = do
  let ctx = saturate props
      lemmas = collectLemmas ctx
      extraDivs = concatMap lemmaDivs lemmas
      udivs = [ (IsUDiv, a, b) | (a, b) <- ctx.acUDivs <> extraDivs ]
      umods = [ (IsUMod, T.Mul a b, c) | (a, b, c) <- ctx.acMulMods ]
      muls = concatMap lemmaMuls lemmas <> ctx.acMuls <> [ (b, a) | (a, b) <- ctx.acMuls ]
        <> [ (a, b) | (a, b, _) <- ctx.acMulMods, isAbstractMul a b ]
  divTruth <- divModTruthFor enc (nubOrd (collectFrom collectDivMods props <> udivs <> umods))
  mulTruth <- mulTruthFor enc (nubOrd muls)
  mulModTruth <- mulModGroundTruth enc props
  pure (divTruth <> mulTruth <> mulModTruth)

mulTruthFor :: Enc -> [(Expr EWord, Expr EWord)] -> Err [SMTEntry]
mulTruthFor enc allMuls = do
  if null allMuls then pure []
  else do
    axioms <- mapM mkGroundTruthAxiom allMuls
    pure $ SMTComment "multiplication ground-truth refinement" : axioms
  where
    mkGroundTruthAxiom :: (Expr EWord, Expr EWord) -> Err SMTEntry
    mkGroundTruthAxiom (a, b) = do
      aenc <- enc a
      benc <- enc b
      let abstract = mulSMT (a, aenc) (b, benc)
          concrete = "(bvmul" `sp` aenc `sp` benc <> ")"
      pure $ SMTCommand $ "(assert (= " <> abstract <> " " <> concrete <> "))"

-- | Encode div/mod operations using magnitudes, bounds and relations between terms.
-- This is all the first phase knows about division; the native ops only enter
-- when a satisfiable query is re-checked.
divModEncoding :: Enc -> [Prop] -> Err [SMTEntry]
divModEncoding enc props = do
  let allDivMods = collectFrom collectDivMods props
  if null allDivMods then pure []
  else do
    let indexedOps = zip [0..] allDivMods
    entries <- concat <$> mapM (uncurry mkOpEncoding) indexedOps
    let links = mkCongruenceLinks indexedOps <> quotientLinks indexedOps <> orderLinks indexedOps
    pure $ (SMTComment "division/modulo encoding (magnitudes, bounds and relations)") : entries <> links
  where
    knownPow2Bound :: Expr EWord -> Maybe W256
    knownPow2Bound (SHL (Lit k) _) = Just k
    knownPow2Bound (Lit n) | n > 0 = Just (fromIntegral $ countTrailingZeros n)
    knownPow2Bound _ = Nothing

    mkOpEncoding :: Int -> DivModOp -> Err [SMTEntry]
    mkOpEncoding idx op@(kind, a, _) = do
      decls <- declareAbsolute enc idx op
      let unsignedResult = resultName kind idx
          absoluteA = absoluteAName idx
          absoluteB = absoluteBName idx

      -- Bound the unsigned quotient with cheap shifts instead of bvudiv. The
      -- bounds hold for any dividend and any k; a left-shift or literal
      -- dividend only suggests a k that is likely to be useful.
      -- The pivot point is |a| >> k (= |a| / 2^k):
      --   - If |b| >= 2^k: result <= |a| >> k  (upper bound)
      --   - If |b| <  2^k and b != 0: result >= |a| >> k  (lower bound)
      let shiftBounds = case (isDiv kind, knownPow2Bound a) of
            (True, Just k) ->
              let kLit = wordAsBV k
                  -- twoPowK = 2^k
                  twoPowK = "(bvshl (_ bv1 256) " <> kLit <> ")"
                  -- shifted = |a| >> k = |a| / 2^k
                  shifted = "(bvlshr" `sp` absoluteA `sp` kLit <> ")"
              in  -- |b| >= 2^k  =>  |a|/|b| <= |a|/2^k
                 [ SMTCommand $ "(assert (=> (bvuge" `sp` absoluteB `sp` twoPowK <> ") (bvule" `sp` unsignedResult `sp` shifted <> ")))"
                  -- |b| < 2^k and |b| != 0  =>  |a|/|b| >= |a|/2^k
                 , SMTCommand $ "(assert (=> "
                   <> "(and (bvult" `sp` absoluteB `sp` twoPowK <> ") (distinct " `sp` absoluteB `sp` zero <> "))"
                   <> "(bvuge" `sp` unsignedResult `sp` shifted <> ")))"
                 ]
            _ -> []
      axiom <- assertAbstEqResult enc unsignedResult op
      let magnitude = [ SMTCommand $ "(assert (bvule" `sp` unsignedResult `sp` absoluteA <> "))"
                      | kind == IsSDiv ]
      pure $ decls <> shiftBounds <> magnitude <> [axiom]

-- For nonzero divisors b and c, q = floor(a/b) and r = floor(a/c)
-- satisfy q >= c iff b*c <= a iff r >= b. If q <= c and r > b,
-- (r-b)*c <= a-b*c < b. Use the leading bit of c to bound the gap.
-- All operands here are unsigned magnitudes, including for SDIV.
quotientLinks :: [(Int, DivModOp)] -> [SMTEntry]
quotientLinks ops =
  [ pair i j (counts Map.! (k, a) <= 4)
  | (i, k, a) <- divisions, (j, l, a') <- divisions, i < j, k == l, a == a' ]
  where
    divisions = [(i, k, a) | (i, (k, a, _)) <- ops, isDiv k]
    -- The gap bounds introduce two variable shifts per pair. Keep the
    -- order relation alone for large groups sharing a dividend.
    counts = Map.fromListWith (+) [((k,a), 1 :: Int) | (_, k, a) <- divisions]
    pair i j detailed =
      let b = absoluteBName i
          c = absoluteBName j
          q = resultName IsUDiv i
          r = resultName IsUDiv j
          nonzero = "(and (distinct" `sp` b `sp` zero <> ") (distinct" `sp` c `sp` zero <> "))"
          size x = "(bvsub (_ bv256 256) (clz256" `sp` x <> "))"
          msb x = "(bvsub (_ bv255 256) (clz256" `sp` x <> "))"
          lower x y = "(bvuge" `sp` y `sp` "(bvlshr" `sp` absoluteAName i `sp` size x <> "))"
          gap d e u v =
            "(=> (and (bvule" `sp` u `sp` e <> ") (bvugt" `sp` v `sp` d <> "))"
            `sp` "(bvule (bvsub" `sp` v `sp` d <> ") (bvlshr (bvsub" `sp` d <> " (_ bv1 256))" `sp` msb e <> ")))"
          order = "(= (bvuge" `sp` q `sp` c <> ") (bvuge" `sp` r `sp` b <> "))"
          body | detailed = "(and" `sp` order `sp` lower b q `sp` lower c r `sp` gap b c q r `sp` gap c b r q <> ")"
               | otherwise = order
      in SMTCommand $ "(assert (=>" `sp` nonzero `sp` body <> "))"

-- Compare a/b with c/d by comparing a*d with c*b. If the query already
-- computes floor(c*b/a), comparing d to that quotient decides the order
-- of the exact ratios. Rounding down preserves the weak order.
orderLinks :: [(Int, DivModOp)] -> [SMTEntry]
orderLinks ops =
  [ link i j t
  | (i, k, a, b) <- divisions, (j, l, c, _) <- divisions, i /= j, k == l
  , Just t <- [Map.lookup (key k [c, b] a) known] ]
  where
    divisions = [ (i, k, factor k a, factor k b)
                | (i, (k, a, b)) <- ops, isDiv k, a /= Lit 0, b /= Lit 0 ]
    known = Map.fromList [(key k [a] b, i) | (i, k, a, b) <- divisions]
    key k xs (d, ys) = (k, product (map fst xs) % d, sort (concatMap snd xs), ys)
    -- Split a product into factors only when the EVM operation
    -- cannot wrap. No symbolic factor is cancelled, since it may be zero.
    factor :: DivModKind -> Expr EWord -> (Integer, [Expr EWord])
    factor k e = case e of
      Lit n -> (magnitude n, [])
      SHL (Lit n) x | n < 256, fits (Lit (2 ^ n)) x -> (2 ^ n, [x])
      T.Mul x y | fits x y -> case asConstMul e of
        Just (n, t) -> (magnitude n, [t])
        Nothing -> (1, sort [x, y])
      _ -> (1, [e])
      where
        magnitude n = let v = toInteger n in if isSigned k then min v (2 ^ (256 :: Int) - v) else v
        fits x y
          | isSigned k = isJust (productRange x y)
          | otherwise = let m = Expr.possibleOnes x in m == 0 || Expr.possibleOnes y <= maxBound `div` m
    link i j t =
      let nonzero x = "(distinct" `sp` absoluteBName x `sp` zero <> ")"
          q = resultName IsUDiv
      in SMTCommand $ "(assert (=> (and" `sp` nonzero i `sp` nonzero j `sp` nonzero t <> ")"
           `sp` "(ite (bvule" `sp` absoluteBName j `sp` q t <> ")"
           `sp` "(bvule" `sp` q i `sp` q j <> ") (bvuge" `sp` q i `sp` q j <> "))))"

-- | Congruence: if two ops of the same kind have equal magnitude inputs,
-- their results are equal. Signed and unsigned ops are linked separately so
-- a signed op is never tied to an unsigned op (and vice versa).
mkCongruenceLinks :: [(Int, DivModOp)] -> [SMTEntry]
mkCongruenceLinks indexedOps = concatMap linkKind [minBound ..]
  where
    linkKind kind = concatMap (mkPairLinks kind) (allPairs (opsOfKind kind))
    opsOfKind want = [i | (i, (k, _, _)) <- indexedOps, k == want]
    allPairs xs = [(i, j) | i <- xs, j <- xs, i < j]
    mkPairLinks kind (i, j) =
      [ SMTCommand $ "(assert (=> "
          <> "(and (=" `sp` absoluteAName i `sp` absoluteAName j <> ") (="
             `sp` absoluteBName i `sp` absoluteBName j <> "))"
          <> "(=" `sp` resultName kind i `sp` resultName kind j <> ")))" ]

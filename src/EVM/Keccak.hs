{- |
    Module: EVM.Keccak
    Description: Expr passes to determine Keccak assumptions
-}
module EVM.Keccak (keccakAssumptions, canonicalKeccaks, KeccakAssumptions(..), KeccakWords(..), concreteKeccaks, concreteKeccakValues, findKeccakPropsExprs) where

import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Type.Equality ((:~:)(Refl))
import Data.List (partition, tails)
import Witch (unsafeInto)

import EVM.Traversals
import EVM.Types
import EVM.Expr
import EVM.Keccak.Preimages
import EVM.HashCons (withMemoMap)
import EVM.Traversals.Children (mapPropChildrenM)


findKeccakPropsExprs :: [Prop] -> [Expr Buf] -> [Expr Storage] -> Set (Expr EWord)
findKeccakPropsExprs ps bufs stores = Set.fromList $
  concatMap (foldPropOnce keccaks []) ps
  <> concatMap (foldExprOnce keccaks []) bufs
  <> concatMap (foldExprOnce keccaks []) stores
  where
    keccaks :: Expr a -> [Expr EWord]
    keccaks e@(Keccak _) = [e]
    keccaks _ = []


uniquePairs :: [a] -> [(a,a)]
uniquePairs xs = [(x,y) | (x:ys) <- Data.List.tails xs, y <- ys]

-- | A keccak with its input and the input's length, computed once per keccak, not per pair
data KeccakInput = KeccakInput { hash :: Expr EWord, input :: Expr Buf, len :: Expr EWord }

keccakInput :: Map.Map Int (Expr Buf) -> Expr EWord -> KeccakInput
keccakInput env k@(Keccak b) = KeccakInput k b (bufLength (resolveSpine b))
  where
    -- the buffers are often variables, whose definitions have concrete lengths. Only the
    -- write chain down to the base buffer decides the length, so the values written, which
    -- can nest every earlier keccak, are left alone
    resolveSpine :: Expr Buf -> Expr Buf
    resolveSpine = \case
      GVar (BufVar n) | Just def <- Map.lookup n env -> resolveSpine def
      WriteWord i v buf -> WriteWord i v (resolveSpine buf)
      WriteByte i v buf -> WriteByte i v (resolveSpine buf)
      CopySlice so d sz src dst -> CopySlice so d sz src (resolveSpine dst)
      e -> e
keccakInput _ _ = internalError "expected keccak expression"

injProp :: (KeccakInput, KeccakInput) -> Prop
injProp (k1, k2) = PImpl (PEq k1.hash k2.hash) (sameInput k1 k2)

-- | The solver's arrays may differ past the hashed length, where keccak doesn't
-- look, so with a concrete length compare only the bytes it hashes, and assert
-- congruence: comparing whole arrays gives two hashes for one input.
sameInput :: KeccakInput -> KeccakInput -> Prop
sameInput k1 k2 = case (k1.len, k2.len) of
  (Lit la, Lit lb) | la /= lb -> PBool False
  (Lit n, lb) | n <= maxComparedLen -> lb .== Lit n .&& bytesEq n
  (la, Lit n) | n <= maxComparedLen -> la .== Lit n .&& bytesEq n
  (la, lb) -> (a .== b) .&& (la .== lb)
  where
    a = k1.input
    b = k2.input
    bytesEq 0 = PBool True
    bytesEq n = foldr1 (.&&) (zipWith (.==) (inputWords n a) (inputWords n b))

-- | The words of the first n bytes of a keccak's input. A whole word is one readWord in
-- SMT, not a concat of 32 selects.
inputWords :: W256 -> Expr Buf -> [Expr EWord]
inputWords 0 _ = []
inputWords n buf = [chunk o | o <- [0, 32 .. n - 1]]
  where
    chunk o
      | n - o >= 32 = readWord (Lit o) buf
      | otherwise = readBytes (unsafeInto (n - o)) (Lit o) buf

maxComparedLen :: W256
maxComparedLen = 1024

-- | Rewrites each keccak of an input of concrete length up to 'maxComparedLen' to hash a
-- buffer built from the input's bytes, innermost keccaks first, and each word of bit fields to
-- its 'bitFieldForm', with the bits the props force to zero. Two programs that write the
-- same bytes in different ways then hash the same term, which the solver gets for free,
-- instead of having to prove the inputs equal, hash by hash.
canonicalKeccaks :: [Prop] -> [Prop]
canonicalKeccaks ps = withMemoMap go $ \m -> mapM (one m) ps
  where
    one :: (forall x . Expr x -> IO (Expr x)) -> Prop -> IO Prop
    one m p = case p of
      PEq l@(Lit 0) x -> PEq l <$> belowFact m x
      PEq x l@(Lit 0) -> (`PEq` l) <$> belowFact m x
      _ -> mapPropChildrenM m p
    -- The operations 'knownZeroBits' looks through stay as they are: rewritten with the zero
    -- bits learned from this very prop, they would make it trivially true
    belowFact :: (forall x . Expr x -> IO (Expr x)) -> Expr EWord -> IO (Expr EWord)
    belowFact m = \case
      Or a b -> Or <$> belowFact m a <*> belowFact m b
      And k@(Lit _) x -> And k <$> belowFact m x
      SHL n@(Lit _) x -> SHL n <$> belowFact m x
      x -> m x
    zeros = knownZeroBits ps
    go :: Expr a -> Expr a
    go e = case asWordRefl e of
      Just Refl -> keccakWord (bitFieldFormWith zeros e)
      Nothing -> e
    keccakWord k@(Keccak b) = case bufLength b of
      Lit n | n > 0, n <= maxComparedLen, canon <- canonicalInput zeros n b, bufLength canon == Lit n -> Keccak canon
      _ -> k
    keccakWord e = e

canonicalInput :: Map.Map (Expr EWord) W256 -> W256 -> Expr Buf -> Expr Buf
canonicalInput zeros n b = foldl' chunk (ConcreteBuf "") [0, 32 .. n - 1]
  where
    chunk acc o
      | n - o >= 32 = writeWord (Lit o) (wordOf [byte (o + i) | i <- [0 .. 31]]) acc
      | otherwise = foldl' (\a i -> writeByte (Lit i) (byte i) a) acc [o .. n - 1]
    -- reading through a write leaves the written word's byte unsimplified
    byte i = case readByte (Lit i) b of
      IndexWord k w -> case indexWord k w of
        -- as the SMT encoding of readWord: byte k of a word read at o is the byte at o + k, mod 2^256
        IndexWord (Lit k') (ReadWord o src) | k' <= 31 -> readByte (add o (Lit k')) src
        x -> x
      x -> x
    wordOf bs@(IndexWord (Lit 0) v : _) | bs == [IndexWord (Lit k) v | k <- [0 .. 31]] = v
    wordOf bs = bitFieldFormWith zeros (joinBytes bs)

-- | A keccak whose input has a concrete length of at most 'maxComparedLen' bytes, with the
-- words of its input
data KeccakWords = KeccakWords { hash :: Expr EWord, len :: W256, words :: [Expr EWord] }

data KeccakAssumptions = KeccakAssumptions
  { props :: [Prop]
  -- | keccaks to encode as a function of their input words, with inverse functions from
  -- the hash to the length and to each word: congruence and injectivity without pairs
  , byWords :: [KeccakWords]
  }

congruenceProp :: (KeccakInput, KeccakInput) -> Prop
congruenceProp (k1, k2) = PImpl (sameInput k1 k2) (PEq k1.hash k2.hash)


-- | Assumptions about the given keccaks:
--   1. Output range: each is in [keccakMin, 2^256 - 1 - distance], so that it does not collide
--      with a value type's storage slot, also with an offset below the distance added.
--   2. Injectivity and congruence. Keccaks of inputs with concrete, short lengths are
--      returned as 'byWords', for the SMT encoder to state both without pairs; the others
--      get them for each pair (avoiding quantifiers).
--   3. Distance: the results of different inputs are at least the given distance apart, so
--      that the fields of different mappings and arrays do not overlap. Only for pairs whose
--      keccaks satisfy @spaced@, e.g. those used as storage slots: it is two 256-bit
--      subtractions per pair. A concrete keccak used as a slot is usually a literal by now, so
--      a symbolic keccak satisfying @spaced@ is kept apart from every concrete one.
keccakAssumptions :: W256 -> (Expr EWord -> Bool) -> Map.Map Int (Expr Buf) -> [Expr EWord] -> KeccakAssumptions
keccakAssumptions distance spaced env keccaks = KeccakAssumptions (injectivity <> congruence <> minValue <> minDiffOfPairs) byWords
  where
    -- Concrete hash values are asserted separately by the SMT encoder.
    (concrete, symbolic) = partition (isConcrete . fst) [(concretizeKeccakParam k, spaced k) | k <- keccaks]
    isConcrete (Keccak (ConcreteBuf _)) = True
    isConcrete _ = False
    symInputs = [(keccakInput env k, sp) | (k, sp) <- symbolic]
    concInputs = map (keccakInput env . fst) concrete
    symPairs = uniquePairs symInputs
    -- a pair of keccaks that both have words needs no assumption of its own
    keccakPairs = filter (\(a, b) -> Prelude.not (hasWords a && hasWords b)) $
      [(a, b) | ((a, _), (b, _)) <- symPairs] <> [(s, c) | (s, _) <- symInputs, c <- concInputs]
    hasWords :: KeccakInput -> Bool
    hasWords k = case k.len of
      Lit n -> n <= maxComparedLen
      _ -> False
    symWords = [k | (k, _) <- symInputs, hasWords k]
    -- concrete keccaks only matter against symbolic ones
    byWords = if null symWords then [] else map toWords (symWords <> filter hasWords concInputs)
    toWords :: KeccakInput -> KeccakWords
    toWords k = case k.len of
      Lit n -> KeccakWords k.hash n (inputWords n k.input)
      _ -> internalError "expected a concrete length"
    spacedPairs = [(a, b) | ((a, True), (b, True)) <- symPairs] <> [(s, c) | (s, True) <- symInputs, c <- concInputs]
    injectivity = map injProp keccakPairs
    congruence = map congruenceProp keccakPairs
    minValue = map (minProp . fst) symbolic
      where
        minProp :: Expr EWord -> Prop
        minProp k@(Keccak _) = PAnd (PGEq k (Lit keccakMin)) (PLEq k (Lit (maxBound - distance)))
        minProp _ = internalError "expected keccak expression"
    minDiffOfPairs = map minDistance spacedPairs
     where
      minDistance :: (KeccakInput, KeccakInput) -> Prop
      minDistance (ka, kb) = PImpl (PNeg (sameInput ka kb)) (PAnd req1 req2)
        where
          req1 = (PGEq (Sub ka.hash kb.hash) (Lit distance))
          req2 = (PGEq (Sub kb.hash ka.hash) (Lit distance))

concretizeKeccakParam :: Expr EWord -> Expr EWord
concretizeKeccakParam (Keccak buf) = Keccak (concKeccakSimpExpr buf)
concretizeKeccakParam _ = internalError "Cannot happen"


type KeccakValue = (Expr Buf, W256)
concreteKeccaks :: [Prop] -> Set KeccakValue
concreteKeccaks ps = direct <> Set.map (\(pre, h) -> (ConcreteBuf (toBytes pre), h)) recovered
  where
  direct = foldMap concreteKeccakValues ps
  known = Map.fromList [(h, fromBytes bs) | (ConcreteBuf bs, h) <- Set.toList direct]
  recovered = recoverSlots (Set.filter (>= 256) slots) bigKeys known
  (slots, keys) = foldMap (foldPropOnce literals mempty) ps
  bigKeys = Set.toList $ Set.filter (> 255) keys
  literals :: forall a. Expr a -> (Set W256, Set W256)
  literals = \case
    SLoad (Lit k) _ -> (Set.singleton k, mempty)
    SStore (Lit k) _ _ -> (Set.singleton k, mempty)
    ConcreteStore m -> (Map.keysSet m, Set.fromList (Map.elems m))
    Lit w -> (mempty, Set.singleton w)
    -- a hash written as the parent slot of a mapping or array is only bytes in the input
    Keccak buf -> (Set.fromList [w | off <- [0, 32], Lit w <- [readWord (Lit off) buf]], mempty)
    _ -> mempty

-- | Concrete hashes present in a term, without recovering preimages of literals.
concreteKeccakValues :: TraversableTerm a => a -> Set KeccakValue
concreteKeccakValues = foldTermOnce compute Set.empty
  where
  compute :: forall a. Expr a -> Set KeccakValue
  compute = \case
    Keccak buf -> do
      let b = concKeccakSimpExpr buf
      case b of
        buff@(ConcreteBuf bs) -> Set.singleton (buff, keccak' bs)
        _ -> Set.empty
    _ -> Set.empty

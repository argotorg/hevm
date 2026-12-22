{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE StaticPointers #-}

{-|
   Helper functions for working with Expr instances.
   All functions here will return a concrete result if given a concrete input.
-}
module EVM.Expr
  ( -- * Constants
    maxLit
  , maxLitSigned
  , minLitSigned

    -- * Stack Ops
  , op1
  , op2
  , op3
  , normArgs

    -- * Arithmetic
  , add
  , sub
  , mul
  , div
  , sdiv
  , mod
  , smod
  , addmod
  , mulmod
  , exp
  , oddInverse
  , possibleOnes
  , Bounds(..)
  , propBounds
  , shiftedBounds
  , upperWithBounds
  , wrapInterval
  , asWord
  , substWord
  , sex

    -- * Comparisons / Booleans
  , lt
  , gt
  , leq
  , geq
  , slt
  , sgt
  , eq
  , iszero

    -- * Bit operations
  , and
  , or
  , xor
  , not
  , shl
  , shr
  , sar
  , clz

    -- * Props
  , peq
  , pleq

    -- * Buffers
  , readByte
  , readBytes
  , readWord
  , readWordFromRuns
  , upperBound
  , lowerBound
  , maxBytes
  , copySlice
  , canonKeccakBuf
  , writeByte
  , writeWord
  , bufLength
  , bufLengthEnv
  , minLength
  , concretePrefix
  , take
  , drop
  , toList
  , fromList
  , simplifyReads

    -- * Storage
  , readStorage'
  , readStorage
  , filterStoreByReadSlot
  , writeStorage
  , concStoreContains
  , insertConcStoreBase
  , getAddr
  , getLogicalIdx

    -- * Storage patterns / helpers
  , pattern MappingSlot
  , pattern ArraySlotWithOffs
  , pattern ArraySlotWithOffs2
  , pattern ArraySlotZero
  , idsDontMatch
  , slotPos
  , litToKeccak

    -- * Decomposition
  , safeToDecomposeProp
  , decomposeStorage
  , decomposeStorageProps
  , accessedLogicalStores

    -- * Simplification
  , simplify
  , simplifyProps
  , simplifyProp

    -- * Conversions
  , litAddr
  , litCode
  , exprToAddr
  , wordToAddr

    -- * Other helpers
  , isLitWord
  , isSuccess
  , isFailure
  , isPartial
  , isSymAddr
  , indexWord
  , padByte
  , joinBytes
  , eqByte
  , min
  , max
  , containsNode
  , inRange
  , constPropagate
  , bitFieldForm
  , bitFieldFormWith
  , knownZeroBits
  , asWordRefl
  , concKeccakSimpExpr
  , concKeccakProps
  , concKeccakSimpProps
  , hashConsProp
  , concKeccakOnePass
  , checkLHSConstProp
  , checkLHSConst
  , maybeLitByteSimp
  , maybeLitWordSimp
  , enumerateViaSmallSubterm
  , splitLitIte
  , maybeLitAddrSimp
  , maybeConcStoreSimp
  ) where

import Prelude hiding (LT, GT, exp, drop, take, not, and, or, div, mod, min, max)
import Prelude qualified (div, mod, not, take, min, max)
import Control.Monad (guard, unless, when)
import Control.Monad.ST (ST)
import Control.Monad.State (put, get, gets, modify', evalState, execState, State)
import Data.Bits hiding (And, Xor, xor)
import Data.Bits qualified (xor)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.DoubleWord (Word160(..), signedWord, unsignedWord, Int256, Word256(Word256), Word128(Word128))
import Data.List (sort, sortOn, find, (\\))
import Data.Map qualified as LMap
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe, isJust, isNothing, fromMaybe, listToMaybe)
import Data.Semigroup (Any, Any(..), getAny)
import Data.Set qualified as Set
import Data.Typeable
import Data.Vector qualified as V
import Data.Vector (Vector)
import Data.Vector.Mutable qualified as MV
import Data.Vector.Mutable (MVector)
import Data.Vector.Storable qualified as VS
import Data.Vector.Storable.ByteString
import Data.Word (Word8, Word32)
import Witch (unsafeInto, into, tryInto)
import Data.Containers.ListUtils (nubOrd)

import EVM.HashCons qualified as HC
import EVM.Keccak.Preimages (Preimage(..), Table, fromBytes, lookupSlot, smallArrays, keccakMin, keccakMax)
import EVM.Traversals
import EVM.Traversals.Children (mapChildrenM, mapPropChildrenM)
import Data.Functor.Identity (Identity(..))
import Data.Functor ((<&>))
import EVM.Types

-- ** Constants **

maxLit :: W256
maxLit = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

maxLitSigned :: W256
maxLitSigned = 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

minLitSigned :: W256
minLitSigned = 0x8000000000000000000000000000000000000000000000000000000000000000

-- ** Stack Ops ** ---------------------------------------------------------------------------------


op1 :: (Expr EWord -> Expr EWord)
    -> (W256 -> W256)
    -> Expr EWord -> Expr EWord
op1 _ concrete (Lit x) = Lit (concrete x)
op1 symbolic _ x = symbolic x

op2 :: (Expr EWord -> Expr EWord -> Expr EWord)
    -> (W256 -> W256 -> W256)
    -> Expr EWord -> Expr EWord -> Expr EWord
op2 _ concrete (Lit x) (Lit y) = Lit (concrete x y)
op2 symbolic _ x y = symbolic x y

op3 :: (Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord)
    -> (W256 -> W256 -> W256 -> W256)
    -> Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord
op3 _ concrete (Lit x) (Lit y) (Lit z) = Lit (concrete x y z)
op3 symbolic _ x y z = symbolic x y z

-- | If a given binary op is commutative, then we always order the arguments.
-- This makes writing pattern matches in the simplifier easier.
-- It will also force Lit to be the 1st argument, since Lit is the 1st element of Expr (see Types.hs).
normArgs :: (Expr EWord -> Expr EWord -> Expr EWord) -> (W256 -> W256 -> W256) -> Expr EWord -> Expr EWord -> Expr EWord
normArgs sym conc l r = if l <= r then doOp l r else doOp r l
  where
    doOp = op2 sym conc

instance StackWord (Expr EWord) where
  asExprWord = id
  fromExprWord = id
  literalWord = Lit
  finishWord = HC.hashConsExpr
  unaryWord = op1
  binaryWord = op2
  commutativeWord = normArgs
  ternaryWord = op3

instance StackWord W256 where
  asExprWord = Lit
  fromExprWord (Lit x) = x
  fromExprWord x = fromMaybe (forceLit x) (maybeLitWordSimp x)
  literalWord = id
  finishWord = id
  unaryWord _ f = f
  binaryWord _ f = f
  commutativeWord _ f = f
  ternaryWord _ f = f

-- Integers

add :: StackWord w => w -> w -> w
add = commutativeWord Add (+)

sub :: StackWord w => w -> w -> w
sub = binaryWord Sub (-)

mul :: StackWord w => w -> w -> w
mul = commutativeWord Mul (*)

div :: StackWord w => w -> w -> w
div = binaryWord Div (\x y -> if y == 0 then 0 else Prelude.div x y)

signed256 :: W256 -> Int256
signed256 (W256 w) = signedWord w

sdiv :: StackWord w => w -> w -> w
sdiv = binaryWord SDiv (\x y ->
  let sx, sy :: Int256
      sx = signed256 x
      sy = signed256 y
  in if y == 0 then 0 else W256 (unsignedWord (sx `quot` sy)))

mod :: StackWord w => w -> w -> w
mod = binaryWord Mod (\x y -> if y == 0 then 0 else x `Prelude.mod` y)

smod :: StackWord w => w -> w -> w
smod = binaryWord SMod (\x y ->
  let sx, sy :: Int256
      sx = signed256 x
      sy = signed256 y
  in if y == 0
     then 0
     else W256 (unsignedWord (sx `rem` sy)))

addmod :: StackWord w => w -> w -> w -> w
addmod = ternaryWord AddMod (\x y z ->
  if z == 0 then 0
  else fromIntegral $ (into @Integer x + into y) `Prelude.mod` into z)

mulmod :: StackWord w => w -> w -> w -> w
mulmod = ternaryWord MulMod (\x y z ->
  if z == 0 then 0
  else fromIntegral $ (into @Integer x * into y) `Prelude.mod` into z)

exp :: StackWord w => w -> w -> w
exp = binaryWord Exp (^)

-- The caller has bounded the index to the width of an EVM word.
boundedWordInt :: W256 -> Int
boundedWordInt (W256 (Word256 _ (Word128 _ low))) = fromIntegral low

sex :: StackWord w => w -> w -> w
sex = binaryWord SEx (\bytes x ->
  if bytes >= 32 then x
  else let n = boundedWordInt bytes * 8 + 7 in
    if testBit x n
    then x .|. complement (bit n - 1)
    else x .&. (bit n - 1))

-- Booleans

lt :: StackWord w => w -> w -> w
lt = binaryWord LT (\x y -> if x < y then 1 else 0)

gt :: StackWord w => w -> w -> w
gt = binaryWord GT (\x y -> if x > y then 1 else 0)

leq :: Expr EWord -> Expr EWord -> Expr EWord
leq = op2 LEq (\x y -> if x <= y then 1 else 0)

geq :: Expr EWord -> Expr EWord -> Expr EWord
geq = op2 GEq (\x y -> if x >= y then 1 else 0)

slt :: StackWord w => w -> w -> w
slt = binaryWord SLT (\x y ->
  let sx, sy :: Int256
      sx = signed256 x
      sy = signed256 y
  in if sx < sy then 1 else 0)

sgt :: StackWord w => w -> w -> w
sgt = binaryWord SGT (\x y ->
  let sx, sy :: Int256
      sx = signed256 x
      sy = signed256 y
  in if sx > sy then 1 else 0)

eq :: StackWord w => w -> w -> w
eq = commutativeWord Eq (\x y -> if x == y then 1 else 0)

iszero :: StackWord w => w -> w
iszero = unaryWord IsZero (\x -> if x == 0 then 1 else 0)

-- Bits

and :: StackWord w => w -> w -> w
and = commutativeWord And (.&.)

or :: StackWord w => w -> w -> w
or = commutativeWord Or (.|.)

xor :: StackWord w => w -> w -> w
xor = commutativeWord Xor Data.Bits.xor

not :: StackWord w => w -> w
not = unaryWord Not complement

shl :: StackWord w => w -> w -> w
shl = binaryWord SHL (\x y -> if x >= 256 then 0 else shiftL y (boundedWordInt x))

shr :: StackWord w => w -> w -> w
shr = binaryWord
  (\x y -> case (x, y) of
             -- simplify function selector checks
             (Lit 0xe0, ReadWord (Lit idx) buf)
               -> joinBytes (
                    replicate 28 (LitByte 0) <>
                      [ readByte (Lit idx) buf
                      , readByte (Lit $ idx + 1) buf
                      , readByte (Lit $ idx + 2) buf
                      , readByte (Lit $ idx + 3) buf])
             _ -> SHR x y)
  (\x y -> if x > 256 then 0 else shiftR y (boundedWordInt x))

sar :: StackWord w => w -> w -> w
sar = binaryWord SAR (\x y ->
  let msb = testBit y 255
      asSigned = signed256 y
  in if x >= 255 then
       if msb then maxBound else 0
     else
       W256 $ unsignedWord $ shiftR asSigned (boundedWordInt x))

clz :: StackWord w => w -> w
clz = unaryWord CLZ (\x -> if x == 0 then 256 else fromIntegral $ countLeadingZeros x)

-- | Extract a field through masks, ORs and constant left shifts.
packedField :: W256 -> Int -> Expr EWord -> Maybe (Expr EWord)
packedField mask offset e
  | mask /= 0, mask .&. (mask + 1) == 0, offset + width <= 256 = go offset e
  | otherwise = Nothing
  where
    width = popCount mask
    go :: Int -> Expr EWord -> Maybe (Expr EWord)
    go k = \case
      Lit c -> Just $ Lit (mask .&. shiftR c k)
      Or a b -> or <$> go k a <*> go k b
      And (Lit c) f ->
        let visible = mask .&. shiftR c k
        in if visible == 0 then Just (Lit 0) else and (Lit visible) <$> go k f
      Mul (Lit c) f | Just j <- log2W c -> shifted k j f
      SHL (Lit j) f | j < 256 -> shifted k (unsafeInto j) f
      f | k == 0 -> Just $ and (Lit mask) f
      _ -> Nothing
    shifted k j f
      | j >= k + width = Just (Lit 0)
      | j <= k = go (k - j) f
      | otherwise = Nothing

log2W :: W256 -> Maybe Int
log2W c = if c /= 0 && popCount c == 1 then Just (countTrailingZeros c) else Nothing

-- Props

peq :: (Typeable a) => Expr a -> Expr a -> Prop
peq (Lit x) (Lit y) = PBool (x == y)
peq (LitAddr x) (LitAddr y) = PBool (x == y)
peq (LitByte x) (LitByte y) = PBool (x == y)
peq (ConcreteBuf x) (ConcreteBuf y) = PBool (x == y)
peq (ConcreteStore x) (ConcreteStore y) = PBool (Map.filter (/= 0) x == Map.filter (/= 0) y)
peq a b
  | a == b = PBool True
  | otherwise = let args = sort [a, b]
     in PEq (args !! 0) (args !! 1)

pleq :: Expr EWord -> Expr EWord -> Prop
pleq (Lit a) (Lit b) = PBool (a <= b)
pleq a b
  | a == b = PBool True
  | otherwise = PLEq a b

-- ** Bufs ** --------------------------------------------------------------------------------------


-- | Extracts the byte at a given index from a Buf.
--
-- We do our best to return a concrete value wherever possible, but fallback to
-- an abstract expression if necessary. Note that a Buf is an infinite
-- structure, so reads outside of the bounds of a ConcreteBuf return 0. This is
-- inline with the semantics of calldata and memory, but not of returndata.

-- | Every byte is zero, e.g. a copy of zeros onto zeros: any read gives 0,
-- whatever the offsets and sizes
zeroContents :: Expr Buf -> Bool
zeroContents = \case
  ConcreteBuf b -> BS.all (== 0) b
  CopySlice _ _ _ src dst -> zeroContents src && zeroContents dst
  WriteWord _ (Lit 0) b -> zeroContents b
  WriteByte _ (LitByte 0) b -> zeroContents b
  _ -> False

-- fully concrete reads
readByte :: Expr EWord -> Expr Buf -> Expr Byte
readByte (Lit x) (ConcreteBuf b)
  = if x <= unsafeInto (maxBound :: Int) && i < BS.length b
    then LitByte (BS.index b i)
    else LitByte 0x0
  where
    i :: Int
    i = case x of
          (W256 (Word256 _ (Word128 _ x'))) -> unsafeInto x'

readByte _ b | zeroContents b = LitByte 0
readByte i@(Lit x) (WriteByte (Lit idx) val src)
  = if x == idx
    then val
    else readByte i src
readByte i@(Lit x) (WriteByte (And (Lit idx) _) _ src)
  | x > idx = readByte i src
readByte i@(Lit x) (WriteWord (Lit idx) val src)
  = if x - idx < 32
    then case val of
           (Lit _) -> indexWord (Lit $ x - idx) val
           ReadWord {} -> indexWord (Lit $ x - idx) val
           _ -> IndexWord (Lit $ x - idx) val
    else readByte i src
-- reading a byte that is before the CopySlice destination region, so just read from dst
-- We must ensure dstOffset + size does not wrap past maxBound.
-- When size is symbolic, we bound dstOffset to ensure no wrapping is possible.
readByte i@(Lit x) (CopySlice _ (Lit dstOffset) _ _ dst)
  | dstOffset > x
  , dstOffset <= (maxBound :: W256) - maxBytes
  = readByte i dst
readByte i@(Lit x) (CopySlice _ (Lit dstOffset) (Lit size) _ dst)
  | dstOffset > x
  , dstOffset + size >= dstOffset
  = readByte i dst
readByte i@(Lit x) (CopySlice (Lit srcOffset) (Lit dstOffset) (Lit size) src dst)
  = if x - dstOffset < size
    then readByte (Lit $ x - (dstOffset - srcOffset)) src
    else readByte i dst
-- inside the copied region, from a symbolic source offset: SMT reads the source at the wrapped
-- sum too
readByte (Lit x) (CopySlice srcOffset (Lit dstOffset) (Lit size) src _)
  | x - dstOffset < size
  = readByte (add srcOffset (Lit $ x - dstOffset)) src
readByte i@(Lit x) buf@(CopySlice _ (Lit dstOffset) (Lit size) _ dst)
  -- the byte we are trying to read is completely outside of the sliced region
  = if x - dstOffset >= size
    then readByte i dst
    else ReadByte (Lit x) buf

-- offsets from the same symbolic base
readByte i (WriteWord j val src)
  | Just d <- offsetDiff i j = if d < 32 then indexWord (Lit d) val else readByte i src
readByte i (WriteByte j val src)
  | Just d <- offsetDiff i j = if d == 0 then val else readByte i src

-- fully abstract reads
readByte i buf = ReadByte i buf


-- | Reads n bytes starting from idx in buf and returns a left padded word
--
-- If n is >= 32 this is the same as readWord
readBytes :: Int -> Expr EWord -> Expr Buf -> Expr EWord
readBytes (Prelude.min 32 -> n) idx buf
  = joinBytes [readByte (add idx (Lit . unsafeInto $ i)) buf | i <- [0 .. n - 1]]

-- | Static upper bound on a word expression (unsigned, no wrap), or Nothing.
upperBound :: Expr EWord -> Maybe W256
upperBound e = case (simplifyNoLitToKeccak e) of
  Lit n         -> Just n
  And (Lit m) _ -> Just m
  Mod _ (Lit b)
    | b == 0    -> Just 0
    | otherwise -> Just (b - 1)
  Div a (Lit b)
    | b == 0    -> Just 0
    | otherwise -> upperBound a >>= \ua -> Just (ua `Prelude.div` b)
  Mul (Lit a) b -> mulBound a b
  Add (Lit a) b -> addBound a b
  SHR (Lit n) b
    | n >= 256  -> Just 0
    | otherwise -> upperBound b >>= \ub ->
        Just (ub `shiftR` fromIntegral n)
  _ -> Nothing
  where
    mulBound a b
      | a == 0    = Just 0
      | otherwise = upperBound b >>= \ub ->
          if ub == 0 then Just 0
          else if ub <= (maxBound :: W256) `Prelude.div` a then Just (a * ub)
          else Nothing
    addBound a b = upperBound b >>= \ub ->
      if a <= (maxBound :: W256) - ub then Just (a + ub) else Nothing

-- | Static lower bound on a word expression (unsigned)
lowerBound :: Expr EWord -> W256
lowerBound = \case
  Lit n -> n
  Sub (Lit c) b | Just ub <- upperBound b, ub <= c -> c - ub
  Max a b -> Prelude.max (lowerBound a) (lowerBound b)
  _ -> 0

-- | The bits of a word expression that can be 1, looking a few levels deep
possibleOnes :: Expr EWord -> W256
possibleOnes = go (8 :: Int)
  where
    go 0 _ = maxLit
    go d e = let r = go (d - 1) in case e of
      Lit x -> x
      And a b -> r a .&. r b
      Or a b -> r a .|. r b
      Xor a b -> r a .|. r b
      SHR (Lit n) x -> if n >= 256 then 0 else r x `shiftR` fromIntegral n
      SHL (Lit n) x -> if n >= 256 then 0 else r x `shiftL` fromIntegral n
      LT {} -> 1
      GT {} -> 1
      LEq {} -> 1
      GEq {} -> 1
      SLT {} -> 1
      SGT {} -> 1
      Eq {} -> 1
      IsZero {} -> 1
      EqByte {} -> 1
      CLZ {} -> 0x1ff
      WAddr {} -> 0xffffffffffffffffffffffffffffffffffffffff
      ITE _ t f -> r t .|. r f
      Min a b -> fill (Prelude.min (r a) (r b))
      Max a b -> fill (Prelude.max (r a) (r b))
      Add a b -> let x = fill (r a); y = fill (r b)
                 in if x <= maxLit - y then fill (x + y) else maxLit
      Mul (Lit c) x | Just k <- log2W c -> r x `shiftL` k
      Mul a b -> let x = fill (r a); y = fill (r b)
                 in if x == 0 || y == 0 then 0 else if x <= maxLit `Prelude.div` y then fill (x * y) else maxLit
      _ -> maxLit
    -- every bit up to the highest set one: bounds any value whose bits are a subset
    fill v = if v == 0 then 0 else maxLit `shiftR` countLeadingZeros v

-- | Drops the OR operands that cannot set a visible bit, looking through literal masks and
-- shifts. Nothing if there is none.
dropHidden :: W256 -> Expr EWord -> Maybe (Expr EWord)
dropHidden visible = \case
  Or a b
    | visible .&. possibleOnes a == 0 -> Just (fromMaybe b (dropHidden visible b))
    | visible .&. possibleOnes b == 0 -> Just (fromMaybe a (dropHidden visible a))
    | otherwise -> case (dropHidden visible a, dropHidden visible b) of
        (Nothing, Nothing) -> Nothing
        (a', b') -> Just (EVM.Expr.or (fromMaybe a a') (fromMaybe b b'))
  And (Lit m) x -> EVM.Expr.and (Lit m) <$> dropHidden (visible .&. m) x
  SHL (Lit k) x | k < 256 -> shl (Lit k) <$> dropHidden (visible `shiftR` unsafeInto k) x
  SHR (Lit k) x | k < 256 -> shr (Lit k) <$> dropHidden (visible `shiftL` unsafeInto k) x
  Mul (Lit c) x | Just k <- log2W c -> mul (Lit c) <$> dropHidden (visible `shiftR` k) x
  _ -> Nothing

-- | The inverse of an odd number mod 2^256, by Newton's iteration: each step doubles the
-- correct low bits, starting from the 3 that an odd number is its own inverse in
oddInverse :: W256 -> W256
oddInverse k = iterate (\i -> i * (2 - k * i)) k !! 7

-- | Moves an operation into the leaves of ITE trees with literal leaves, where it folds.
-- Merged branches nest such trees, e.g. a value multiplied by a constant per set bit.
liftLitITE :: Expr EWord -> Maybe (Expr EWord)
liftLitITE = \case
  Add a b -> two add a b
  Sub a b -> two sub a b
  Mul a b -> two mul a b
  Exp a b -> two EVM.Expr.exp a b
  Div a b -> two EVM.Expr.div a b
  Mod a b -> two EVM.Expr.mod a b
  And a b -> two EVM.Expr.and a b
  Or a b -> two EVM.Expr.or a b
  Xor a b -> two EVM.Expr.xor a b
  Eq a b -> two eq a b
  LT a b -> two lt a b
  SLT a b -> two slt a b
  SHL a b -> two shl a b
  SHR a b -> two shr a b
  SAR a b -> two sar a b
  IsZero a@(ITE {}) | Just _ <- leaves a -> Just (onLeaves iszero a)
  Not a@(ITE {}) | Just _ <- leaves a -> Just (onLeaves EVM.Expr.not a)
  _ -> Nothing
  where
    two :: (Expr EWord -> Expr EWord -> Expr EWord) -> Expr EWord -> Expr EWord -> Maybe (Expr EWord)
    two op a b = case (a, b) of
      (Lit _, Lit _) -> Nothing
      (ITE c t f, ITE c' t' f') | c == c', Just _ <- leaves a, Just _ <- leaves b ->
        Just (ite c (fromMaybe (op t t') (two op t t')) (fromMaybe (op f f') (two op f f')))
      _ | Just n <- leaves a, Just m <- leaves b, n * m <= maxLeaves ->
        Just (onLeaves (\x -> onLeaves (op x) b) a)
      _ -> Nothing
    maxLeaves = 128
    leaves :: Expr EWord -> Maybe Int
    leaves = \case
      Lit _ -> Just 1
      ITE _ t f -> do
        n <- (+) <$> leaves t <*> leaves f
        if n <= maxLeaves then Just n else Nothing
      _ -> Nothing
    onLeaves :: (Expr EWord -> Expr EWord) -> Expr EWord -> Expr EWord
    onLeaves g (ITE c t f) = ite c (onLeaves g t) (onLeaves g f)
    onLeaves g l = g l
    ite c t f = if t == f then t else ITE c t f

-- | The difference of two offsets from the same base, mod 2^256
offsetDiff :: Expr EWord -> Expr EWord -> Maybe W256
offsetDiff i j = case (split i, split j) of
  ((a, x), (b, y)) | x == y -> Just (a - b)
  _ -> Nothing
  where
    split :: Expr EWord -> (W256, Maybe (Expr EWord))
    split (Add (Lit c) x) = (c, Just x)
    split (Lit c) = (c, Nothing)
    split x = (0, Just x)

-- | True if the WriteWord at @wIdx@ is provably disjoint from the 32-byte
--   read at @i@. Sound mod 2^256: requires both windows to fit below 2^256.
writeDisjointFromReadWord :: W256 -> Expr EWord -> Bool
writeDisjointFromReadWord i = \case
  Add (Lit c) x
    | Just ux <- upperBound x ->
        let cI        = toInteger c
            uxI       = toInteger ux
            iI        = toInteger i
            maxI      = toInteger (maxBound :: W256)
            writeMaxI = cI + uxI + 31
            readMaxI  = iI + 31
        in readMaxI <= maxI
           && writeMaxI <= maxI
           && (cI > readMaxI || writeMaxI < iI)
  _ -> False

-- | Reads the word starting at idx from the given buf
readWord :: Expr EWord -> Expr Buf -> Expr EWord
readWord idx buf@(AbstractBuf _) = ReadWord idx buf
readWord _ b | zeroContents b = Lit 0
readWord idx b@(WriteWord idx' val buf)
  -- the word we are trying to read exactly matches a WriteWord
  | idx == idx' = val
  -- WriteWord provably disjoint via interval bounds (Add (Lit c) X, X bounded)
  | Lit i <- idx, writeDisjointFromReadWord i idx' = readWord idx buf
  -- offsets from the same symbolic base that are at least a word apart, either way round
  | Just d <- offsetDiff idx idx', d >= 32, d <= maxWord256 - 31 = readWord idx buf
  | otherwise = case (idx, idx') of
    (Lit i, Lit i') ->
      if i' - i >= 32 && i' - i <= (maxBound :: W256) - 31
      -- the region we are trying to read is completely outside of the WriteWord
      then readWord idx buf
      -- the region we are trying to read partially overlaps the WriteWord
      else readWordFromBytes idx b
    -- we do not have enough information to statically determine whether or not
    -- the region we want to read overlaps the WriteWord
    _ -> readWordFromBytes idx b
readWord i@(Lit idx) (WriteByte (Lit idx') _ buf)
  | idx' - idx >= 32 = readWord i buf
readWord i (WriteByte j _ buf)
  | Just d <- offsetDiff j i, d >= 32 = readWord i buf
-- reading a Word that is before the CopySlice destination region, so just read from dst
-- We must ensure x+32 and dstOffset+size do not wrap past maxBound.
-- When size is symbolic, we bound dstOffset to ensure no wrapping is possible.
readWord i@(Lit x) (CopySlice _ (Lit dstOffset) _ _ dst)
  | dstOffset >= x + 32
  , x + 32 >= x
  , dstOffset <= (maxBound :: W256) - maxBytes
  = readWord i dst
readWord i@(Lit x) (CopySlice _ (Lit dstOffset) (Lit size) _ dst)
  | dstOffset >= x + 32
  , x + 32 >= x
  , dstOffset + size >= dstOffset
  = readWord i dst
-- reading a Word that is past the end of the CopySlice destination region
readWord i@(Lit x) (CopySlice _ (Lit dstOffset) _ _ dst)
  | x >= dstOffset + maxBytes
  , dstOffset + maxBytes >= dstOffset
  , x + 31 >= x
  = readWord i dst
readWord i@(Lit x) (CopySlice _ (Lit dstOffset) (Lit size) _ dst)
  | x >= dstOffset + size
  , dstOffset + size >= dstOffset
  , x + 31 >= x
  = readWord i dst
readWord (Lit idx) b@(CopySlice (Lit srcOff) (Lit dstOff) (Lit size) src dst)
  -- the region we are trying to read is enclosed in the sliced region
  | (idx - dstOff) < size && 32 <= size - (idx - dstOff) = readWord (Lit $ srcOff + (idx - dstOff)) src
  -- the region we are trying to read is completely outside of the sliced region
  | (idx - dstOff) >= size && (idx - dstOff) <= (maxBound :: W256) - 31 = readWord (Lit idx) dst
  -- the region we are trying to read partially overlaps the sliced region
  | otherwise = readWordFromBytes (Lit idx) b
readWord i b = readWordFromBytes i b

-- Attempts to read a concrete word from a buffer by reading 32 individual bytes and joining them together
-- returns an abstract ReadWord expression if a concrete word cannot be constructed
readWordFromBytes :: Expr EWord -> Expr Buf -> Expr EWord
readWordFromBytes (Lit idx) (ConcreteBuf bs)
  =  case tryInto idx of
      Right i -> Lit $ word $ padRight 32 $ BS.take 32 $ BS.drop i bs
      Left _ -> if noOverflow then Lit 0 else Lit . word $ wrappedBytes
        where
          noOverflow = idx <= (maxBound :: W256) - 31
          wrappedBytes = zeroes <> bytesFromBeginning
          fromEnd :: Int = fromIntegral ((maxBound :: W256) - idx + 1)
          fromBeginning = 32 - fromEnd
          zeroes = BS.replicate fromEnd 0
          bytesFromBeginning = padRight 32 $ BS.take fromBeginning bs


readWordFromBytes idx buf@(AbstractBuf _) = ReadWord idx buf
readWordFromBytes i@(Lit idx) buf
  -- idx+31 must not wrap past maxBound (would make [idx..idx+31] empty)
  | idx + 31 < idx = ReadWord i buf
  | otherwise = let
    bytes = [readByte (Lit i') buf | i' <- [idx .. idx + 31]]
  in if all isLitByte bytes
     then Lit (bytesToW256 . mapMaybe maybeLitByteSimp $ bytes)
     else ReadWord i buf
readWordFromBytes idx buf = ReadWord idx buf

-- | Consecutive bytes of a word read, by where they come from: literals, bytes of a
-- written word from byte 'first' on, or bytes of a buffer from 'start' on
data ByteRun
  = LitRun [Word8]
  | WordRun (Expr EWord) W256 W256
  | BufRun (Expr Buf) W256 W256

-- | A word read that straddles writes, like calldata's selector bytes and its
-- first argument, as the parts of what was written, shifted into place and or-ed
-- together, which reads better than the whole buffer under a ReadWord
readWordFromRuns :: Expr EWord -> Expr Buf -> Maybe (Expr EWord)
readWordFromRuns (Lit idx) buf | idx + 31 >= idx = do
  sources <- mapM byteSource [readByte (Lit i) buf | i <- [idx .. idx + 31]]
  let runs = foldr addByte [] sources
  guard $ length runs >= 2 && length runs <= 3 && Prelude.not (all isLitRun runs)
  pure $ foldr1 EVM.Expr.or (zipWith place (scanl (+) 0 (map runLength runs)) runs)
  where
    byteSource :: Expr Byte -> Maybe ByteRun
    byteSource = \case
      LitByte v -> Just (LitRun [v])
      IndexWord (Lit j) w | j < 32 -> Just (WordRun w j 1)
      -- reading the buffer itself would rewrite the read into itself, forever
      ReadByte (Lit k) b | b /= buf -> Just (BufRun b k 1)
      _ -> Nothing
    addByte r [] = [r]
    addByte r (next : rest) = case (r, next) of
      (LitRun a, LitRun b) -> LitRun (a <> b) : rest
      (WordRun w j n, WordRun w' j' n') | w == w', j + n == j' -> WordRun w j (n + n') : rest
      (BufRun b k n, BufRun b' k' n') | b == b', k + n == k' -> BufRun b k (n + n') : rest
      _ -> r : next : rest
    isLitRun = \case LitRun _ -> True; _ -> False
    runLength = \case
      LitRun vs -> unsafeInto (length vs)
      WordRun _ _ n -> n
      BufRun _ _ n -> n
    -- a run at byte p of the result: its bytes moved to the top of a word, then down to p
    place p = \case
      r@(LitRun vs) -> Lit (bytesToW256 vs `shiftL` unsafeInto (8 * (32 - p - runLength r)))
      WordRun w j n -> moved p n (if j == 0 then w else shl (Lit (8 * j)) w)
      BufRun b k n -> moved p n (ReadWord (Lit k) b)
    moved p n top =
      let low = if n == 32 then top else shr (Lit (8 * (32 - n))) top
      in if p + n == 32 then low else shl (Lit (8 * (32 - p - n))) low
readWordFromRuns _ _ = Nothing

{- | Copies a slice of src into dst.

        0           srcOffset       srcOffset + size     length src
        ┌--------------┬------------------┬-----------------┐
   src: |              | ------ sl ------ |                 |
        └--------------┴------------------┴-----------------┘

        0     dstOffset       dstOffset + size     length dst
        ┌--------┬------------------┬-----------------┐
   dst: |   hd   |                  |       tl        |
        └--------┴------------------┴-----------------┘
-}

-- The maximum number of bytes we will expand as part of simplification
--     this limits the amount of memory we will use while simplifying to ~1 GB / rewrite
--     note that things can still stack up, e.g. N such rewrites could eventually eat
--     N*1GB.
maxBytes :: W256
maxBytes = into (maxBound :: Word32) `Prelude.div` 8

maxWord256 :: W256
maxWord256 = W256 (maxBound :: Word256)

copySlice :: Expr EWord -> Expr EWord -> Expr EWord -> Expr Buf -> Expr Buf -> Expr Buf

-- Copying zero bytes is a no-op
copySlice _ _ (Lit 0) _ dst = dst

-- An empty source reads as zeros at any offset
copySlice srcOffset dstOffset size src@(ConcreteBuf "") dst
  | srcOffset /= Lit 0 = copySlice (Lit 0) dstOffset size src dst

-- copying 32 bytes can be rewritten to a WriteWord on dst (e.g. CODECOPY of args during constructors)
copySlice srcOffset dstOffset (Lit 32) src dst = writeWord dstOffset (readWord srcOffset src) dst

-- Fully concrete copy
copySlice a@(Lit srcOffset) b@(Lit dstOffset) c@(Lit size) d@(ConcreteBuf src) e@(ConcreteBuf dst)
  | dstOffset < maxBytes
  , size < maxBytes
  , srcOffset + (size - 1) >= srcOffset -- srcOffset must not wrap; size 0 is handled above
  = let hd = padRight (unsafeInto dstOffset) $ BS.take (unsafeInto dstOffset) dst
        sl = if srcOffset > unsafeInto (BS.length src)
          then BS.replicate (unsafeInto size) 0
          else padRight (unsafeInto size) $ BS.take (unsafeInto size) (BS.drop (unsafeInto srcOffset) src)
        tl = BS.drop (unsafeInto dstOffset + unsafeInto size) dst
    in ConcreteBuf $ hd <> sl <> tl
  | otherwise = CopySlice a b c d e

-- A window of src that reads as literal bytes is copied from those bytes, so src is not kept:
-- e.g. an MCOPY within memory would otherwise contain the memory twice
copySlice (Lit srcOffset) d sz@(Lit size) src dst
  | symbolicSrc src, size <= 256, srcOffset + (size - 1) >= srcOffset
  , Just bs <- mapM (litByte . (\i -> readByte (Lit i) src)) [srcOffset .. srcOffset + (size - 1)]
  = copySlice (Lit 0) d sz (ConcreteBuf (BS.pack bs)) dst
  where
    symbolicSrc :: Expr Buf -> Bool
    symbolicSrc = \case ConcreteBuf _ -> False; _ -> True
    litByte :: Expr Byte -> Maybe Word8
    litByte = \case LitByte b -> Just b; _ -> Nothing

-- Drop source bytes that a concrete copy window cannot observe.
copySlice s@(Lit srcOffset) d@(Lit _) sz@(Lit size) src@(WriteWord {}) dst
  | Just src' <- trimToWindow srcOffset size src, src' /= src
  = copySlice s d sz src' dst

-- Drop what the copy overwrites in dst.
copySlice s d@(Lit dstOffset) sz@(Lit size) src dst
  | dstOffset < maxBytes, size < maxBytes
  , dst' <- trimOverwritten dstOffset (dstOffset + size) dst, dst' /= dst
  = copySlice s d sz src dst'

-- concrete indices & abstract src (may produce a concrete result if we are
-- copying from a concrete region of src). It reads a byte at a time, and without
-- gas, symbolic execution can copy hundreds of megabytes.
copySlice s@(Lit srcOffset) d@(Lit dstOffset) sz@(Lit size) src ds@(ConcreteBuf dst)
  | dstOffset < maxBytes, size <= 65536, srcOffset + (size-1) >= srcOffset = let
    hd = padRight (unsafeInto dstOffset) $ BS.take (unsafeInto dstOffset) dst
    sl = [readByte (Lit i) src | i <- [srcOffset .. srcOffset + (size - 1)]]
    tl = BS.drop (unsafeInto dstOffset + unsafeInto size) dst
    in if all isLitByte sl
       then ConcreteBuf $ hd <> (BS.pack . (mapMaybe maybeLitByteSimp) $ sl) <> tl
       else CopySlice s d sz src ds
  | otherwise = CopySlice s d sz src ds

copySlice srcOff dstOff (Lit size) (WriteWord srcOff2 val base) dstBuff
  -- normalize to offset 0 over an empty buffer, unless it already is
  | size < 32 && srcOff == srcOff2 && (srcOff /= Lit 0 || base /= ConcreteBuf "") = copySlice (Lit 0) dstOff (Lit size) (WriteWord (Lit 0) val (ConcreteBuf "")) dstBuff

-- abstract indices
copySlice srcOffset dstOffset size src dst = CopySlice srcOffset dstOffset size src dst


-- | Canonicalize resolved, word-aligned keccak inputs up to 256 bytes.
-- E.g. a mapping key at slot 3 copied out of scratch memory,
--   CopySlice (Lit 256) (Lit 0) (Lit 64) (WriteWord (Lit 256) key (WriteWord (Lit 288) (Lit 3) mem)) (ConcreteBuf "")
-- becomes the 'MappingSlot' form
--   WriteWord (Lit 0) key (ConcreteBuf (word256Bytes 0 <> word256Bytes 3))
canonKeccakBuf :: Expr Buf -> Maybe (Expr Buf)
canonKeccakBuf (ConcreteBuf _) = Nothing
canonKeccakBuf buf = case bufLength buf of
  Lit n | n >= 32, n <= 256, n `Prelude.mod` 32 == 0, noWrap buf ->
    let ws = [(i, w, literal w) | i <- [0, 32 .. n - 32], let w = readWord (Lit i) buf]
        base = ConcreteBuf $ BS.concat [maybe (word256Bytes 0) word256Bytes v | (_, _, v) <- ws]
        writes = [(i, w) | (i, w, Nothing) <- ws]
    in if any (\(_, w, _) -> containsNode unresolved w) ws
       then Nothing
       else Just $ foldr (\(i, w) b -> WriteWord (Lit i) w b) base writes
  _ -> Nothing
  where
    -- Keep keccak terms: the solver needs their preimages for collision assumptions.
    literal :: Expr EWord -> Maybe W256
    literal (Lit v) = Just v
    literal _ = Nothing
    -- A wrapped length can hide bytes outside the reconstructed buffer.
    noWrap :: Expr Buf -> Bool
    noWrap (ConcreteBuf _) = True
    noWrap (WriteWord (Lit i) _ b) = i <= maxBound - 32 && noWrap b
    noWrap (WriteByte (Lit i) _ b) = i < maxBound && noWrap b
    noWrap (CopySlice _ (Lit i) (Lit size) _ b) = i <= maxBound - size && noWrap b
    noWrap _ = False
    unresolved :: Expr a -> Bool
    unresolved = \case
      ReadWord _ (AbstractBuf _) -> False
      ReadByte _ (AbstractBuf _) -> False
      ReadWord _ _ -> True
      ReadByte _ _ -> True
      _ -> False

-- | Known differences in keccak inputs, checking lengths and at most eight words.
keccakInputsDiffer :: Expr Buf -> Expr Buf -> Bool
keccakInputsDiffer a b
  | a == b = False
  | otherwise = case (bufLength a, bufLength b) of
      (Lit la, Lit lb)
        | la /= lb -> True
        | la > 0, la <= 256 -> any (differs la) [0, 32 .. la - 1]
      _ -> False
  where
    differs len i =
      let wordAt buf
            | i + 32 <= len = readWord (Lit i) buf
            | otherwise = readBytes (unsafeInto (len - i)) (Lit i) buf
          (oa, xa) = offset (wordAt a)
          (ob, xb) = offset (wordAt b)
      in oa /= ob && xa == xb
    offset :: Expr EWord -> (W256, Expr EWord)
    offset (Lit n) = (n, Lit 0)
    offset (Keccak (ConcreteBuf bs)) = (keccak' bs, Lit 0)
    offset (Add (Lit n) x) = let (o, base) = offset x in (o + n, base)
    offset (Sub x (Lit n)) = let (o, base) = offset x in (o - n, base)
    offset x = (0, x)

-- | Keep only word writes and base bytes visible in a bounded window.
trimToWindow :: W256 -> W256 -> Expr Buf -> Maybe (Expr Buf)
trimToWindow off size buf
  | off >= maxBytes || size >= maxBytes = Nothing
  | otherwise = go [] buf
  where
    end = off + size
    go :: [(W256, W256)] -> Expr Buf -> Maybe (Expr Buf)
    go shadow (WriteWord i@(Lit idx) v rest)
      | idx >= maxBytes = Nothing
      | idx >= end || idx + 32 <= off = go shadow rest
      | otherwise = writeWord i v <$> go ((idx, idx + 32) : shadow) rest
    go shadow (ConcreteBuf bs) =
      let keep j = j >= off && j < end && all (\(a, b) -> j < a || j >= b) shadow
          bytes = BS.pack [ if keep (unsafeInto j) then b else 0
                          | (j, b) <- zip [0 :: Int ..] (BS.unpack (BS.take (unsafeInto end) bs)) ]
      -- Preserve padding so zero-slot mapping preimages remain 64 bytes.
      in Just $ ConcreteBuf bytes
    go _ _ = Nothing

-- | Drops the writes in a buffer that lie within [start, end), and zeroes the concrete
-- bytes there, keeping the length: whatever is copied over that window replaces them.
trimOverwritten :: W256 -> W256 -> Expr Buf -> Expr Buf
trimOverwritten start end = go
  where
    go = \case
      WriteWord i@(Lit idx) v rest
        | idx >= start && idx <= end && end - idx >= 32 -> go rest
        | otherwise -> WriteWord i v (go rest)
      WriteWord i v rest -> WriteWord i v (go rest)
      WriteByte i@(Lit idx) v rest
        | idx >= start && idx < end -> go rest
        | otherwise -> WriteByte i v (go rest)
      WriteByte i v rest -> WriteByte i v (go rest)
      b@(ConcreteBuf bs)
        | start < end, unsafeInto start < BS.length bs, BS.any (/= 0) window ->
            ConcreteBuf $ hd <> BS.replicate (BS.length window) 0 <> tl
        | otherwise -> b
        where
          (hd, rest) = BS.splitAt (unsafeInto start) bs
          (window, tl) = BS.splitAt (unsafeInto (end - start)) rest
      b -> b

writeByte :: Expr EWord -> Expr Byte -> Expr Buf -> Expr Buf
writeByte (Lit offset) (LitByte val) (ConcreteBuf "")
  | offset < maxBytes
  = ConcreteBuf $ BS.replicate (unsafeInto offset) 0 <> BS.singleton val
writeByte o@(Lit offset) b@(LitByte byte) buf@(ConcreteBuf src)
  | offset < maxBytes
    = ConcreteBuf $ (padRight (unsafeInto offset) $ BS.take (unsafeInto offset) src)
                 <> BS.pack [byte]
                 <> BS.drop (unsafeInto offset + 1) src
  | otherwise = WriteByte o b buf
writeByte offset byte src = WriteByte offset byte src


writeWord :: Expr EWord -> Expr EWord -> Expr Buf -> Expr Buf
writeWord o@(Lit offset) (WAddr (LitAddr val)) b@(ConcreteBuf _)
  | offset < maxBytes && offset + 32 < maxBytes
  = writeWord o (Lit $ into val) b
writeWord (Lit offset) (Lit val) (ConcreteBuf "")
  | offset < maxBytes && offset + 32 < maxBytes
  = ConcreteBuf $ BS.replicate (unsafeInto offset) 0 <> word256Bytes val
writeWord o@(Lit offset) v@(Lit val) buf@(ConcreteBuf src)
  | offset < maxBytes && offset + 32 < maxBytes
    = ConcreteBuf $ (padRight (unsafeInto offset) $ BS.take (unsafeInto offset) src)
                 <> word256Bytes val
                 <> BS.drop ((unsafeInto offset) + 32) src
  | otherwise = WriteWord o v buf
writeWord idx val b@(WriteWord idx' val' buf)
  -- if the indices match exactly then we just replace the value in the current write and return
  | idx == idx' = WriteWord idx val buf
  -- push the write below a lower one it can't overlap; only for i > i', so this terminates
  | Lit i <- idx, Lit i' <- idx', i > i', i - i' >= 32, i <= maxWord256 - 31
  = WriteWord idx' val' (writeWord idx val buf)
  | otherwise = WriteWord idx val (hideBase idx b)
writeWord offset val src = WriteWord offset val (hideBase offset src)

-- | Zeroes the bytes a word written at the offset hides in the concrete buffer a few writes below,
-- keeping its length, so that two buffers differing only there become the same term
hideBase :: Expr EWord -> Expr Buf -> Expr Buf
hideBase (Lit off) buf = fromMaybe buf (go (8 :: Int) buf)
  where
    go 0 _ = Nothing
    go _ (ConcreteBuf bs)
      | off < len, BS.any (/= 0) (BS.take 32 (BS.drop o bs))
      = Just $ ConcreteBuf (BS.take o bs <> BS.replicate (Prelude.min 32 (BS.length bs - o)) 0 <> BS.drop (o + 32) bs)
      | otherwise = Nothing
      where
        len = unsafeInto (BS.length bs) :: W256
        o = unsafeInto off :: Int
    go d (WriteWord i v b) = WriteWord i v <$> go (d - 1) b
    go d (WriteByte i v b) = WriteByte i v <$> go (d - 1) b
    go d (CopySlice so dof sz src dst) = CopySlice so dof sz src <$> go (d - 1) dst
    go _ _ = Nothing
hideBase _ buf = buf


-- | Returns the length of a given buffer
--
-- If there are any writes to abstract locations, or CopySlices with an
-- abstract size or dstOffset, an abstract expression will be returned.
bufLength :: Expr Buf -> Expr EWord
bufLength = bufLengthEnv mempty False

bufLengthEnv :: Map.Map Int (Expr Buf) -> Bool -> Expr Buf -> Expr EWord
bufLengthEnv env useEnv buf = go (Lit 0) buf
  where
    go :: Expr EWord -> Expr Buf -> Expr EWord
    go l (ConcreteBuf b) = EVM.Expr.max l (Lit (unsafeInto . BS.length $ b))
    go l (AbstractBuf b) = EVM.Expr.max l (BufLength (AbstractBuf b))
    go l (WriteWord idx _ b) = go (EVM.Expr.max l (add idx (Lit 32))) b
    go l (WriteByte idx _ b) = go (EVM.Expr.max l (add idx (Lit 1))) b
    go l (CopySlice _ _ (Lit 0) _ dst) = go l dst
    go l (CopySlice _ dstOffset size@(Lit _) _ dst) = go (EVM.Expr.max l (add dstOffset size)) dst
    -- a copy of zero bytes does not grow dst, whatever its dstOffset
    go l (CopySlice _ dstOffset size _ dst) = go (ITE (iszero size) l (EVM.Expr.max l (add dstOffset size))) dst

    go l (GVar (BufVar a)) | useEnv =
      case Map.lookup a env of
        Just b -> go l b
        Nothing -> internalError "cannot compute length of open expression"
    go l (GVar (BufVar a)) = EVM.Expr.max l (BufLength (GVar (BufVar a)))

-- | Return the minimum possible length of a buffer. In the case of an
-- abstract buffer, it is the largest write that is made on a concrete
-- location. Parameterized by an environment for buffer variables.
minLength :: Map.Map Int (Expr Buf) -> Expr Buf -> Maybe Integer
minLength bufEnv = go 0
  where
    go :: W256 -> Expr Buf -> Maybe Integer
    -- base cases
    go l (AbstractBuf _) = if l == 0 then Nothing else Just $ into l
    go l (ConcreteBuf b) = Just . into $ Prelude.max (unsafeInto . BS.length $ b) l
    -- writes to a concrete index
    go l (WriteWord (Lit idx) _ b) = go (Prelude.max l (idx + 32)) b
    go l (WriteByte (Lit idx) _ b) = go (Prelude.max l (idx + 1)) b
    go l (CopySlice _ (Lit dstOffset) (Lit size) _ dst) = go (Prelude.max (dstOffset + size) l) dst
    -- writes to an abstract index are ignored
    go l (WriteWord _ _ b) = go l b
    go l (WriteByte _ _ b) = go l b
    go l (CopySlice _ _ _ _ b) = go l b
    go l (GVar (BufVar a)) = do
      b <- Map.lookup a bufEnv
      go l b

-- returns the largest prefix that is guaranteed to be concrete (if one exists)
-- partial: will hard error if we encounter an input buf with a concrete size > 500mb
-- partial: will hard error if the prefix is > 500mb
concretePrefix :: Expr Buf -> Vector Word8
concretePrefix b = V.create $ do
    v <- MV.new (fromMaybe 1024 inputLen)
    (filled, v') <- go 0 v
    pure $ MV.take filled v'
  where

    -- if our prefix is > 500mb then we have other issues and should just bail...
    maxIdx :: Num i => i
    maxIdx = 500 * (10 ^ (6 :: Int))

    -- attempts to compute a concrete length for the input buffer
    inputLen :: Maybe Int
    inputLen = case bufLength b of
      Lit s -> if s > maxIdx
        then internalError "concretePrefix: input buffer size exceeds 500mb"
        -- unsafeInto: s is <= 500,000,000
        else Just (unsafeInto s)
      _ -> Nothing

    -- recursively reads successive bytes from `b` until we reach a symbolic
    -- byte returns the large index read from and a reference to the mutable
    -- vec (might not be the same as the input because of the call to grow)
    go :: forall s . Int -> MVector s Word8 -> ST s (Int, MVector s Word8)
    go i v
      -- if the prefix is very large then bail
      | i >= maxIdx = internalError "concretePrefix: prefix size exceeds 500mb"
      -- if the input buffer has a concrete size, then don't read past the end
      | Just mr <- inputLen, i >= mr = pure (i, v)
      -- double the size of the vector if we've reached the end
      | i >= MV.length v = do
        v' <- MV.grow v (MV.length v)
        go i v'
      -- read the byte at `i` in `b` into `v` if it is concrete, or halt if we've reached a symbolic byte
      -- unsafeInto: i will always be positive
      | otherwise = case readByte (Lit . unsafeInto $ i) b of
          LitByte byte -> do
            MV.write v i byte
            go (i+1) v
          _ -> pure (i, v)


-- | Returns the first n bytes of buf
take :: W256 -> Expr Buf -> Expr Buf
take n = slice (Lit 0) (Lit n)


-- | Returns everything but the first n bytes of buf
drop :: W256 -> Expr Buf -> Expr Buf
drop n buf = slice (Lit n) (sub (bufLength buf) (Lit n)) buf

slice :: Expr EWord -> Expr EWord -> Expr Buf -> Expr Buf
slice offset size src = copySlice offset (Lit 0) size src mempty


toList :: Expr Buf -> Maybe (V.Vector (Expr Byte))
toList (AbstractBuf _) = Nothing
toList (ConcreteBuf bs) = Just $ V.fromList $ LitByte <$> BS.unpack bs
toList buf = case bufLength buf of
  Lit l -> if l <= unsafeInto (maxBound :: Int)
              then Just $ V.generate (unsafeInto l) (\i -> readByte (Lit $ unsafeInto i) buf)
              else internalError "overflow when converting buffer to list"
  _ -> Nothing

fromList :: V.Vector (Expr Byte) -> Expr Buf
fromList bs = case all isLitByte bs of
  True -> ConcreteBuf . vectorToByteString . VS.convert $ V.map getLitByte bs
  -- we want to minimize the size of the resulting expression, so we do two passes:
  --   1. write all concrete bytes to some base buffer
  --   2. write all symbolic writes on top of this buffer
  -- this is safe because each write in the input vec is to a single byte at a distinct location
  -- runs in O(2n) time, and has pretty minimal allocation & copy overhead in
  -- the concrete part (a single preallocated vec, with no copies)
  False -> V.ifoldl' applySymWrites (ConcreteBuf concreteBytes) bs
  where
    getLitByte :: (Expr Byte) -> Word8
    getLitByte (LitByte w) = w
    getLitByte _ = internalError "Impossible!"

    concreteBytes :: ByteString
    concreteBytes = vectorToByteString $ VS.generate (V.length bs) (\idx ->
      case bs V.! idx of
        LitByte b -> b
        _ -> 0)

    applySymWrites :: Expr Buf -> Int -> Expr Byte -> Expr Buf
    applySymWrites buf _ (LitByte _) = buf
    applySymWrites buf idx by = WriteByte (Lit $ unsafeInto idx) by buf

instance Semigroup (Expr Buf) where
  (ConcreteBuf a) <> (ConcreteBuf b) = ConcreteBuf $ a <> b
  a <> b = copySlice (Lit 0) (bufLength a) (bufLength b) b a

instance Monoid (Expr Buf) where
  mempty = ConcreteBuf ""

-- | Removes any irrelevant writes when reading from a buffer
simplifyReads :: Expr a -> Expr a
simplifyReads = \case
  ReadWord (Lit idx) b -> readWord (Lit idx) b
  ReadByte (Lit idx) b -> readByte (Lit idx) b
  a -> a

-- ** Storage ** -----------------------------------------------------------------------------------


readStorage' :: Expr EWord -> Expr Storage -> Expr EWord
readStorage' loc store = case readStorage loc store of
                           -- an empty ConcreteStore is total: every slot, even a symbolic one,
                           -- reads 0. Not in readStorage: accessStorage needs the Nothing/SLoad
                           -- results there to drive lazy RPC slot fetching (partial caches).
                           Just (SLoad _ (ConcreteStore m)) | Map.null m -> Lit 0
                           Just v -> v
                           Nothing -> Lit 0

-- | The mapping slot (idx) of a symbolic mapping read keccak(key . idx)
readMappingIdx :: Expr EWord -> Maybe W256
readMappingIdx (MappingSlot idx _)
  | MappingPre _ parent <- fromBytes idx = Just parent
readMappingIdx _ = Nothing

-- | Drop ConcreteStore entries that cannot alias a symbolic mapping read: a concrete key whose
-- recorded keccak preimage identifies a different mapping slot cannot equal keccak(key . idx),
-- by injectivity. Keys with unknown preimage are kept.
filterStoreByReadSlot :: Table -> Expr EWord -> Expr Storage -> Expr Storage
filterStoreByReadSlot preMap slot (ConcreteStore m)
  | Just readSlot <- readMappingIdx slot =
      let keep k = case Map.lookup k preMap of
                     Just (MappingPre _ parent) -> parent == readSlot
                     _ -> True
      in ConcreteStore (Map.filterWithKey (\k _ -> keep k) m)
filterStoreByReadSlot _ _ st = st

data Aliasing = SameSlot | DistinctSlot | MayAlias

-- | Reads the word at the given slot from the given storage expression.
--
-- Note that we return a Nothing instead of a 0x0 if we are reading from a
-- store that is backed by a ConcreteStore or an EmptyStore and there have been
-- no explicit writes to the requested slot. This makes implementing rpc
-- storage lookups much easier. If the store is backed by an AbstractStore we
-- always return a symbolic value.
--
-- When a write blocks the read, the writes below it that cannot alias the slot, or are
-- overwritten by a write above them, are dropped from the returned SLoad.
readStorage :: Expr EWord -> Expr Storage -> Maybe (Expr EWord)
readStorage w st = go (simplifyNoLitToKeccak w) (simplifyNoLitToKeccak st)
  where
    go :: Expr EWord -> Expr Storage -> Maybe (Expr EWord)
    go slot s@(GVar _) = Just $ SLoad slot s
    go slot s@(AbstractStore _ _) = Just $ SLoad slot s
    go slot (ConcreteStore s) | Just l <- concreteSlot slot = Lit <$> Map.lookup l s
    go slot store@(ConcreteStore _) = Just $ SLoad slot store
    go slot (SStore prevSlot val prev) = case aliasing prevSlot slot of
      SameSlot -> Just val
      DistinctSlot -> go slot prev
      -- the writes below that cannot alias are dropped, they only make the term bigger
      MayAlias -> Just $ SLoad slot (dropShadowedWrites (SStore prevSlot val (dropDistinct slot prev)))

    dropDistinct :: Expr EWord -> Expr Storage -> Expr Storage
    dropDistinct slot (SStore k v prev)
      | DistinctSlot <- aliasing k slot = dropDistinct slot prev
      | otherwise = SStore k v (dropDistinct slot prev)
    dropDistinct _ s = s

    -- whether a write to the first slot is seen by a read of the second
    aliasing :: Expr EWord -> Expr EWord -> Aliasing
    aliasing prevSlot slot = case (prevSlot, slot) of
      -- if address and slot match then we return the val in this write
      _ | prevSlot == slot -> SameSlot
      -- distinct literal slots never alias; skip the simplifier-backed checks below
      (Lit _, Lit _) -> DistinctSlot
      (a, b) | Just x <- concreteSlot a, Just y <- concreteSlot b ->
        if x == y then SameSlot else DistinctSlot
      -- DistinctSlot keccaks are at least 256 apart under keccakAssumptions.
      (keccakBase -> Just a, keccakBase -> Just b)
        | keccakInputsDiffer a b -> DistinctSlot
      (a, b) | surelyEqual a b -> SameSlot
      (a, b) | surelyNotEqual a b -> DistinctSlot

      -- slot is for a map + map -> skip write
      (MappingSlot idA _, MappingSlot idB _)       | isMap' idB, isMap' idA, idsDontMatch idA idB  -> DistinctSlot
      (MappingSlot idA keyA, MappingSlot idB keyB) | isMap' idB, isMap' idA, surelyNotEqual keyA keyB -> DistinctSlot

      -- special case of array + map -> skip write
      (ArraySlotWithOffs idA _, Keccak k)          | isMap k, isArray idA -> DistinctSlot
      (ArraySlotWithOffs2 idA _ _, Keccak k)       | isMap k, isArray idA -> DistinctSlot
      (ArraySlotZero idA, Keccak k)                | isMap k, isArray idA -> DistinctSlot

      -- special case of map + array -> skip write
      (Keccak k, ArraySlotWithOffs idA _)          | isMap k, isArray idA -> DistinctSlot
      (Keccak k, ArraySlotWithOffs2 idA _ _)       | isMap k, isArray idA -> DistinctSlot
      (ArraySlotWithOffs idA _, Keccak k)          | isMap k, isArray idA -> DistinctSlot
      (ArraySlotWithOffs2 idA _ _, Keccak k)       | isMap k, isArray idA -> DistinctSlot

      -- Fixed SMALL value will never match Keccak (well, it might, but that's VERY low chance)
      (Lit a, Keccak _) | a < 256 -> DistinctSlot
      (Keccak _, Lit a) | a < 256 -> DistinctSlot

      -- the chance of adding a value <= 2^32 to any given keccack output
      -- leading to an overflow is effectively zero. the chance of an overflow
      -- occurring here is 2^32/2^256 = 2^-224, which is close enough to zero
      -- for our purposes. This lets us completely simplify reads from write
      -- chains involving writes to arrays at literal offsets.
      (Lit a, Add (Lit b) (Keccak _)) | a < 256, b < maxW32 -> DistinctSlot
      (Add (Lit a) (Keccak _) ,Lit b) | b < 256, a < maxW32 -> DistinctSlot

      -- Finding two Keccaks that are < 256 away from each other should be VERY hard
      -- This simplification allows us to deal with maps of structs
      (Add (Lit a2) (Keccak _), Add (Lit b2) (Keccak _)) | a2 /= b2, (if a2 > b2 then a2 - b2 else b2 - a2) < 256 -> DistinctSlot
      (Add (Lit a2) (Keccak _), (Keccak _)) | a2 > 0, a2 < 256 -> DistinctSlot
      ((Keccak _), Add (Lit b2) (Keccak _)) | b2 > 0, b2 < 256 -> DistinctSlot

      -- zero offs vs zero offs
      (ArraySlotZero idA, ArraySlotZero idB)                   | isArray idA, isArray idB, idA /= idB -> DistinctSlot

      -- zero offs vs non-zero offs
      (ArraySlotZero idA, ArraySlotWithOffs idB _)             | isArray idA, isArray idB, idA /= idB -> DistinctSlot
      (ArraySlotZero idA, ArraySlotWithOffs idB (Lit offB))    | isArray idA, idA == idB, offB /= 0  -> DistinctSlot
      (ArraySlotZero idA, ArraySlotWithOffs2 idB _ _)          | isArray idA, isArray idB, idA /= idB -> DistinctSlot

      -- non-zero offs vs zero offs
      (ArraySlotWithOffs idA _, ArraySlotZero idB)             | isArray idA, isArray idB, idA /= idB -> DistinctSlot
      (ArraySlotWithOffs idA (Lit offA), ArraySlotZero idB)    | isArray idA, idA == idB, offA /= 0  -> DistinctSlot

      -- non-zero offs vs non-zero offs, different ids
      (ArraySlotWithOffs idA _, ArraySlotWithOffs idB _)       | isArray idA, isArray idB, idA /= idB -> DistinctSlot

      -- non-zero offs vs non-zero offs, same ids
      (ArraySlotWithOffs idA a, ArraySlotWithOffs idB b)                       | isArray idA, idA == idB,
        surelyNotEqual a b -> DistinctSlot
      (ArraySlotWithOffs idB offB2, ArraySlotWithOffs2 idA offA1 offA2)        | isArray idA, idA == idB,
        surelyNotEqual (Add (Lit offA1) offA2) offB2 -> DistinctSlot
      (ArraySlotWithOffs2 idA offA1 offA2, ArraySlotWithOffs idB offB2)        | isArray idA, idA == idB,
        surelyNotEqual (Add (Lit offA1) offA2) offB2 -> DistinctSlot
      (ArraySlotWithOffs2 idA offA1 offA2, ArraySlotWithOffs2 idB offB1 offB2) | isArray idA, idA == idB,
        surelyNotEqual (Add (Lit offA1) offA2) (Add (Lit offB1) offB2) -> DistinctSlot

      -- we are unable to determine statically whether the read can see the write
      _ -> MayAlias

    -- Evaluate known slots without changing the symbolic preimages used below.
    concreteSlot :: Expr EWord -> Maybe W256
    concreteSlot = \case
      Lit x -> Just x
      Add (Lit o) k -> (o +) <$> concreteSlot k
      Keccak b -> do
        ConcreteBuf bs <- concreteBuf b
        pure $ keccak' bs
      -- e.g. a fixed-size array indexed by a hash: keccak(x) & 255
      e | containsNode (\case Keccak _ -> True; _ -> False) e
        , Lit x <- simplifyNoLitToKeccak (mapExpr (\case k@(Keccak _) -> maybe k Lit (concreteSlot k); k -> k) e)
        -> Just x
      _ -> Nothing
    concreteBuf :: Expr Buf -> Maybe (Expr Buf)
    concreteBuf b@(ConcreteBuf _) = Just b
    -- Only expand word writes within the first 256 bytes.
    concreteBuf (WriteWord i@(Lit off) v b) | off <= 224 =
      writeWord i . Lit <$> concreteSlot v <*> concreteBuf b
    concreteBuf _ = Nothing

    maxW32 :: W256
    maxW32 = into (maxBound :: Word32)
    keccakBase :: Expr EWord -> Maybe (Expr Buf)
    keccakBase (Keccak buf) = Just buf
    keccakBase (Add (Lit off) (Keccak buf)) | off < 256 = Just buf
    keccakBase _ = Nothing
    isArray :: ByteString -> Bool
    isArray b = BS.length b == 32
    isMap :: Expr Buf -> Bool
    isMap b = bufLength b == Lit 64
    isMap' :: ByteString -> Bool
    isMap' b = BS.length b == 64
    surelyNotEqual :: Expr EWord -> Expr EWord -> Bool
    surelyNotEqual a b = case (simplifyNoLitToKeccak (Sub a b)) of
      Lit k | k > 0 -> True
      _ -> False
    surelyEqual :: Expr EWord -> Expr EWord -> Bool
    surelyEqual a b = simplifyNoLitToKeccak (Sub a b) == Lit 0


-- | Drops writes overwritten by a write to the same key above them, whatever lies in between
dropShadowedWrites :: Expr Storage -> Expr Storage
dropShadowedWrites = go Set.empty
  where
    go :: Set.Set (Expr EWord) -> Expr Storage -> Expr Storage
    go seen (SStore k v prev)
      | k `Set.member` seen = go seen prev
      | otherwise = SStore k v (go (Set.insert k seen) prev)
    go _ s = s

-- storage slots for maps are determined by (keccak (bytes32(key) ++ bytes32(id)))
pattern MappingSlot :: ByteString -> Expr EWord -> Expr EWord
pattern MappingSlot idx key = Keccak (WriteWord (Lit 0) key (ConcreteBuf idx))

-- storage slots for arrays are determined by (keccak(bytes32(id)) + offset)
-- note that `normArgs` puts the Lit as the 1st argument to `Add`
pattern ArraySlotWithOffs :: ByteString -> Expr EWord -> Expr EWord
pattern ArraySlotWithOffs id offset = Add offset (Keccak (ConcreteBuf id))

pattern ArraySlotWithOffs2 :: ByteString -> W256 -> Expr EWord -> Expr EWord
pattern ArraySlotWithOffs2 id offs1 offs2 = Add (Lit offs1) (Add offs2 (Keccak (ConcreteBuf id)))

-- special pattern to match the 0th element because the `Add` term gets simplified out
pattern ArraySlotZero :: ByteString -> Expr EWord
pattern ArraySlotZero id = Keccak (ConcreteBuf id)
-- checks if two mapping ids match or not
idsDontMatch :: ByteString -> ByteString -> Bool
idsDontMatch a b = BS.length a >= 64 && BS.length b >= 64 && diff32to64Byte a b
  where
    diff32to64Byte :: ByteString -> ByteString -> Bool
    diff32to64Byte x y = x32 /= y32
      where
       x32 = BS.take 32 $ BS.drop 32 x
       y32 = BS.take 32 $ BS.drop 32 y

slotPos :: Word8 -> ByteString
slotPos pos = BS.replicate 31 0 <> BS.singleton pos

litToKeccak :: Expr a -> Expr a
litToKeccak e = mapExprShared (static (HC.Rewrite go)) e
  where
    go :: Expr a -> Expr a
    go orig@(Lit key) = case lookupSlot smallArrays key of
      Just (ArrayPre parent, _, offset) -> ArraySlotWithOffs (word256Bytes parent) (Lit offset)
      _ -> orig
    go otherNode = otherNode

-- | Writes a value to a key in a storage expression.
--
-- Concrete writes on top of a concrete or empty store will produce a new
-- ConcreteStore, otherwise we add a new write to the storage expression.
writeStorage :: Expr EWord -> Expr EWord -> Expr Storage -> Expr Storage
writeStorage k@(Lit key) v@(Lit val) store = case store of
  ConcreteStore s -> ConcreteStore (Map.insert key val s)
  _ -> SStore k v store
writeStorage key val store@(SStore key' val' prev)
     = if key == key'
       -- if we're overwriting an existing location, then drop the write
       then SStore key val prev
       else case (key, key') of
              -- if we can know statically that the new write doesn't overlap with the existing write, then we continue down the write chain
              -- we impose an ordering relation on the writes that we push down to ensure termination when this routine is called from the simplifier
              (Lit k, Lit k') -> if k > k'
                                 then SStore key' val' (writeStorage key val prev)
                                 else SStore key val store
              -- otherwise stack a new write on top of the the existing write chain
              _ -> SStore key val store
writeStorage key val store = SStore key val store

-- Used to check if the underlying concrete store contains a key. Used to decide
-- if we need to fetch a storage slot from RPC or not
concStoreContains :: Expr EWord -> Expr Storage -> Bool
concStoreContains k@(Lit key) store = case store of
  ConcreteStore s -> Map.member key s
  SStore _ _ s -> concStoreContains k s
  AbstractStore _ _ -> internalError "cannot read deeply into an AbstractStore"
  GVar _ -> internalError "cannot read to a GVar"
concStoreContains _ _ = internalError "readDeepStorage only supports concrete keys"

-- | Records a slot fetched via RPC in the underlying concrete store. It is the pre-state value, so
-- it goes below any writes made since: stacking it on top would shadow them.
insertConcStoreBase :: W256 -> W256 -> Expr Storage -> Expr Storage
insertConcStoreBase key val = \case
  ConcreteStore s -> ConcreteStore (Map.insert key val s)
  SStore k v s -> SStore k v (insertConcStoreBase key val s)
  AbstractStore _ _ -> internalError "cannot insert into an AbstractStore"
  GVar _ -> internalError "cannot insert into a GVar"

getAddr :: Expr Storage -> Maybe (Expr EAddr)
getAddr (SStore _ _ p) = getAddr p
getAddr (AbstractStore a _) = Just a
getAddr (ConcreteStore _) = Nothing
getAddr (GVar _) = internalError "cannot determine addr of a GVar"

getLogicalIdx :: Expr Storage -> Maybe W256
getLogicalIdx (SStore _ _ p) = getLogicalIdx p
getLogicalIdx (AbstractStore _ idx) = idx
getLogicalIdx (ConcreteStore _) = Nothing
getLogicalIdx (GVar _) = internalError "cannot determine addr of a GVar"


-- ** Whole Expression Simplification ** -----------------------------------------------------------


-- We can't currently decompose cases when the FULL returned state is equated
-- This is because the decomposition would need to take into account that ALL
-- maps/arrays/small-slots need to be equivalent. This could be done, but is left
-- as a TODO. Currently this only affects equivalence checking as there is no
-- EVM bytecode to compare the FULL state, so such comparison could only be
-- generated via hevm itself
safeToDecomposeProp :: Prop -> Bool
safeToDecomposeProp p = isJust $ mapPropM' findPEqStore p
  where
    findPEqStore :: Prop -> Maybe Prop
    findPEqStore = \case
      (PEq (SStore {}) (SStore {})) -> Nothing
      (PEq (AbstractStore {}) (SStore {})) -> Nothing
      (PEq (SStore {}) (AbstractStore {})) -> Nothing
      (PEq (AbstractStore {}) (AbstractStore {})) -> Nothing
      a -> Just a

-- | A logical sub-store of the storage of a contract
-- | Turns a storage slot expression into a pair (logical store, index within that store)
inferLogicalStore :: Expr EWord -> Maybe (LogicalStore, Expr EWord)
inferLogicalStore = \case
  Lit a | a >= 256 -> Nothing
  Lit a -> Just (SmallSlots, Lit a)
  -- maps
  (Keccak (ConcreteBuf k)) | BS.length k == 64 -> do
    -- Solidity hashes key || slot; the slot identifies the logical store.
    let key = Lit $ idxToWord (BS.take 32 k)
        idx = idxToWord (BS.drop 32 k)
    Just (MapStore idx, key)
  (MappingSlot idx key) | BS.length idx == 64 -> Just (MapStore $ idxToWord idx, key)
  -- arrays
  (ArraySlotWithOffs idx offset) | BS.length idx == 32 -> Just (ArrayStore $ idxToWord64 idx, offset)
  (ArraySlotWithOffs2 idx offs1 offs2) | BS.length idx == 32 -> Just (ArrayStore $ idxToWord64 idx, Add (Lit offs1) offs2)
  (ArraySlotZero idx) | BS.length idx == 32 -> Just (ArrayStore $ idxToWord64 idx, Lit 0)
  _ -> Nothing
  where
    idxToWord :: ByteString -> W256
    idxToWord = W256 . word256 . (BS.takeEnd 32)
    -- Arrays take the whole `id` and keccak it. It's supposed to be 64B
    idxToWord64 :: ByteString -> W256
    idxToWord64 = W256 . word256 . (BS.takeEnd 64)

-- | Splits storage into logical sub-stores: the small slots (Lit < 256), and one per mapping and
--  per array. A read then only sees the writes to its own logical store, since slots of
--  different logical stores are assumed never to alias.
--
--  Returns Nothing if the key of the read, or of a write below it, is not one of
--  Lit < 256, MappingSlot, ArraySlotWithOffs, ArraySlotWithOffs2, ArraySlotZero.
--  The rewrites done by `readStorage`, which runs before this, try to get keys into that shape.
--
--  We do NOT rewrite stand-alone `SStore`-s (i.e. SStores that are not read), since
--  they are often used to describe a post-state, and are not dispatched as-is to
--  the solver
--
--  Only sound when applied to all the reads of a query at once: use `decomposeStorageProps`
decomposeStorage :: Expr a -> Maybe (Expr a)
decomposeStorage = go
  where
    go :: Expr a -> Maybe (Expr a)
    go (SLoad key store) = tryRewrite key store
    go e = Just e

    tryRewrite :: Expr EWord -> Expr Storage -> Maybe (Expr EWord)
    tryRewrite origKey store = case inferLogicalIdx origKey of
      Just (idx, key) -> do
        base <- setLogicalBase idx store
        pure (SLoad key base)
      _ -> Nothing

    -- The store id is Nothing for the small slots, which keep the name of the original store
    inferLogicalIdx :: Expr EWord -> Maybe (Maybe W256, Expr EWord)
    inferLogicalIdx k = do
      (store, key) <- inferLogicalStore k
      pure $ case store of
        SmallSlots -> (Nothing, key)
        ArrayStore idx -> (Just idx, key)
        MapStore idx -> (Just idx, key)

    -- Updates the logical base store of the given expression if it is safe to do so
    setLogicalBase :: Maybe W256 -> Expr Storage -> Maybe (Expr Storage)

    setLogicalBase idx (AbstractStore addr Nothing) = Just $ AbstractStore addr idx
    setLogicalBase idx (AbstractStore addr idx2) | idx == idx2 = Just $ AbstractStore addr idx
    setLogicalBase _ (AbstractStore _ _) = internalError "we only rewrite idx once, on load"
    setLogicalBase idx (SStore k v prevStorage) = do
      (idx2, key2) <- inferLogicalIdx k
      b <- setLogicalBase idx prevStorage
      -- A write to another logical store cannot change what this read sees
      if idx == idx2 then Just (SStore key2 v b)
      -- b is already rewritten: rewriting it again would misread rewritten
      -- array keys (e.g. Lit 0) as small slots and drop those writes (#1086)
      else Just b

    -- empty concrete base is safe to reuse without any rewriting
    setLogicalBase _ s@(ConcreteStore m) | Map.null m = Just s

    -- a small-slot read must keep the concrete small-slot values
    setLogicalBase Nothing s@(ConcreteStore _) = Just s

    -- if the existing base is concrete but we have writes to only keys < 256
    -- then we can safely rewrite the base to an empty ConcreteStore (safe because we assume keccack(x) > 256)
    setLogicalBase _ (ConcreteStore store) =
      if all (< 256) (Map.keys store)
      then Just (ConcreteStore mempty)
      else Nothing
    setLogicalBase _ (GVar _) = internalError "Unexpected GVar"

-- | Decomposes the storage of all the props, or of none of them
decomposeStorageProps :: [Prop] -> Maybe [Prop]
decomposeStorageProps props
  | all safeToDecomposeProp props && noSlotClash = mapPropsSharedM decomposeStorage (map hashConsProp props)
  | otherwise = Nothing
  where
    -- A logical store is named by its slot alone, so an array and a mapping on the same slot
    -- would be merged into one. Solidity never lays storage out like that, other bytecode can
    noSlotClash = Set.disjoint (Set.fromList [i | ArrayStore i <- stores]) (Set.fromList [i | MapStore i <- stores])
    stores = accessedLogicalStores props

-- | The logical stores that the storage reads and writes of the props access
accessedLogicalStores :: [Prop] -> [LogicalStore]
accessedLogicalStores = concatMap (foldPropOnce accessed [])
  where
    accessed :: Expr a -> [LogicalStore]
    accessed = \case
      SLoad k _ -> fst <$> maybe [] pure (inferLogicalStore k)
      SStore k _ _ -> fst <$> maybe [] pure (inferLogicalStore k)
      _ -> []

-- | Simple recursive match based AST simplification
-- Note: may not terminate!
simplify :: Expr a -> Expr a
simplify e = untilFixpoint (simplifyNoLitToKeccak . litToKeccak) (HC.hashConsExpr e)

simplifyNoLitToKeccak :: Expr a -> Expr a
simplifyNoLitToKeccak l@(Lit _) = l
simplifyNoLitToKeccak s@(ConcreteStore _) = s
simplifyNoLitToKeccak e = untilFixpoint (mapExprShared (static (HC.Rewrite go))) (HC.hashConsExpr e)
  where
    go :: Expr a -> Expr a

    go (Failure a b c) = Failure (simplifyProps a) b c
    go (Partial a b c) = Partial (simplifyProps a) b c
    go (Success a b c d) = Success (simplifyProps a) b c d

    go o@(Add {}) | Just r <- liftLitITE o = r
    go o@(Sub {}) | Just r <- liftLitITE o = r
    go o@(Mul {}) | Just r <- liftLitITE o = r
    go o@(Exp {}) | Just r <- liftLitITE o = r
    go o@(Div {}) | Just r <- liftLitITE o = r
    go o@(Mod {}) | Just r <- liftLitITE o = r
    go o@(And {}) | Just r <- liftLitITE o = r
    go o@(Or {}) | Just r <- liftLitITE o = r
    go o@(Xor {}) | Just r <- liftLitITE o = r
    go o@(Eq {}) | Just r <- liftLitITE o = r
    go o@(EVM.Types.LT {}) | Just r <- liftLitITE o = r
    go o@(SLT {}) | Just r <- liftLitITE o = r
    go o@(SHL {}) | Just r <- liftLitITE o = r
    go o@(SHR {}) | Just r <- liftLitITE o = r
    go o@(SAR {}) | Just r <- liftLitITE o = r
    go o@(IsZero {}) | Just r <- liftLitITE o = r
    go o@(Not {}) | Just r <- liftLitITE o = r

    -- redundant CopySlice
    go (CopySlice (Lit 0x0) (Lit 0x0) (Lit 0x0) _ dst) = dst
    -- We write over dst with data from src. As long as we read from where we write, and
    --    it's the same size, we can just skip the 2nd CopySlice
    go (CopySlice readOff dstOff size2 (CopySlice srcOff writeOff size1 src _) dst) |
      size1 == size2 && readOff == writeOff = CopySlice srcOff dstOff size1 src dst
    -- overwrite empty buf with a buf, return is the buf
    go (CopySlice (Lit 0) (Lit 0) (BufLength src1) src2 (ConcreteBuf "")) | src1 == src2 = src1

    go (Keccak buf) | Just buf' <- canonKeccakBuf buf, buf' /= buf = Keccak buf'

    -- simplify storage
    go (SLoad slot store) = readStorage' slot store
    go (SStore slot val store) = writeStorage slot val store

    -- simplify buffers
    go o@(ReadWord (Lit _) _) = case simplifyReads o of
      ReadWord i@(Lit _) b | Just w <- readWordFromRuns i b -> w
      r -> r
    go (ReadWord idx buf) = readWord idx buf
    go o@(ReadByte (Lit _) _) = simplifyReads o
    go (ReadByte idx buf) = readByte idx buf
    go (BufLength buf) = bufLength buf

    go (WriteWord a b c) = writeWord a b c

    go (WriteByte a b c) = writeByte a b c

    -- eliminate a CopySlice if the resulting buffer is the same as the src buffer
    go (CopySlice (Lit 0) (Lit 0) (Lit s) src (ConcreteBuf ""))
      | bufLength src == (Lit s) = src

    -- truncate some concrete source buffers to the portion relevant for the CopySlice if we're copying a fully concrete region
    go orig@(CopySlice srcOff@(Lit n) dstOff size@(Lit sz)
        -- It doesn't matter what wOffs we write to, because only the first
        -- n+sz of ConcreteBuf will be used by CopySlice
        (WriteWord wOff value (ConcreteBuf buf)) dst)
          -- Let's not deal with overflow
          | n+sz >= n
          , n+sz >= sz
          , n+sz <= maxBytes
            = copySlice srcOff dstOff size
                (WriteWord wOff value (ConcreteBuf simplifiedBuf)) dst
          | otherwise = orig
            where simplifiedBuf = BS.take (unsafeInto (n+sz)) buf
    go (CopySlice a b c d f) = copySlice a b c d f

    go (JoinBytes (LitByte a0)  (LitByte a1)  (LitByte a2)  (LitByte a3)
      (LitByte a4)  (LitByte a5)  (LitByte a6)  (LitByte a7)
      (LitByte a8)  (LitByte a9)  (LitByte a10) (LitByte a11)
      (LitByte a12) (LitByte a13) (LitByte a14) (LitByte a15)
      (LitByte a16) (LitByte a17) (LitByte a18) (LitByte a19)
      (LitByte a20) (LitByte a21) (LitByte a22) (LitByte a23)
      (LitByte a24) (LitByte a25) (LitByte a26) (LitByte a27)
      (LitByte a28) (LitByte a29) (LitByte a30) (LitByte a31)) =
        let b =  map fromIntegral [a0, a1, a2, a3 ,a4, a5, a6, a7
                                  ,a8, a9, a10, a11 ,a12, a13, a14, a15
                                  ,a16, a17, a18, a19 ,a20, a21, a22, a23
                                  ,a24, a25, a26, a27 ,a28, a29, a30, a31]
        in Lit (constructWord256 b)

    go (IndexWord a b) = indexWord a b


    go (SEx a (SEx a2 b)) | a == a2  = sex a b
    go (SEx _ (Lit 0)) = Lit 0
    go (SEx a b) = sex a b

    -- IsZero
    go (IsZero (Keccak _)) = Lit 0
    go (IsZero (IsZero (IsZero a))) = iszero a
    go (IsZero (IsZero (LT x y))) = lt x y
    go (IsZero (IsZero (Eq x y))) = eq x y
    go (IsZero (IsZero a)) = lt (Lit 0) a
    go (IsZero (Xor x y)) = eq x y
    go (IsZero (Sub a b)) = eq a b
    go (IsZero (Or a b)) = EVM.Expr.and (iszero a) (iszero b)
    go (IsZero (Add (Lit c) x)) = eq (Lit (0 - c)) x
    go (IsZero (Not x)) = eq (Lit maxLit) x
    go (IsZero (Mul (Lit k) x)) | odd k = iszero x
    go (IsZero a) = iszero a

    -- ITE (if-then-else) simplification for path merging
    go (ITE (Lit 0) _ f) = f
    go (ITE (Lit _) t _) = t
    go (ITE _ t f) | t == f = t
    go (ITE (IsZero c) t f) = ITE c f t
    go (ITE c (Lit 0) (Lit 1)) = iszero c
    go (ITE c (Lit 1) (Lit 0)) = iszero (iszero c)
    go (ITE c (ITE c' a _) d) | c == c' = ITE c a d -- nested same condition in then
    go (ITE c a (ITE c' _ d)) | c == c' = ITE c a d -- nested same condition in else
    -- the condition is nonzero in the then branch and zero in the else branch,
    -- as in the short-circuit of Solidity's && and ||
    go (ITE c (IsZero c') f) | c == c' = ITE c (Lit 0) f
    go (ITE c t (IsZero c')) | c == c' = ITE c t (Lit 1)
    go (ITE c t c') | c == c' = ITE c t (Lit 0)
    -- the else branch is where c is 0, e.g. ITE y (x * y) 0 is x * y
    go (ITE c t f@(Lit _)) | simplify (zeroing c t) == f = t

    -- syntactic Eq reduction
    -- a literal with a bit the other side can not have
    go (Eq (Lit c) b)
      | c .&. complement (possibleOnes b) /= 0 = Lit 0
    -- cancel injective operations
    go (Eq (Lit c) (Add (Lit d) x)) = eq (Lit (c - d)) x
    go (Eq (Lit c) (Sub (Lit d) x)) = eq (Lit (d - c)) x
    go (Eq (Lit c) (Xor (Lit d) x)) = eq (Lit (Data.Bits.xor c d)) x
    go (Eq (Lit c) (Not x)) = eq (Lit (complement c)) x
    go (Eq (Lit c) (Mul (Lit k) x)) | odd k = eq (Lit (c * oddInverse k)) x
    go (Eq (Add (Lit c) x) (Add (Lit d) y)) = eq (add (Lit (c - d)) x) y
    go (Eq (Not a) (Not b)) = eq a b
    go (Eq a (Add b c))
      | a == b = iszero c
      | a == c = iszero b
    go (Eq a (Sub b c)) | a == b = iszero c
    go (Eq (Lit a) (Lit b))
      | a == b = Lit 1
      | otherwise = Lit 0
    go (Eq (Lit 0) (Sub a b)) = eq a b
    go (Eq (Lit 0) (Xor a b)) = eq a b
    go (Eq (Add a b) c)
      | a == c = iszero b
      | b == c = iszero a
    go (Eq (Sub a b) c) | a == c = iszero b

    go (Eq (Lit a) (Keccak _)) | a < keccakMin || a > keccakMax = Lit 0
    go (Eq (Keccak a) (Keccak b)) | keccakInputsDiffer a b = Lit 0
    go (Eq (Lit 0) a) = iszero a
    go (Eq a b)
      | a == b = Lit 1
      | otherwise = eq a b

    -- COMPARISONS
    -- First special cases

    -- we write at least 32, so if x <= 32, it's FALSE
    go o@(EVM.Types.LT (BufLength (WriteWord {})) (Lit x))
      | x <= 32 = Lit 0
      | otherwise = o
    -- we write at least 32, so if x < 32, it's TRUE
    go o@(EVM.Types.LT (Lit x) (BufLength (WriteWord {})))
      | x < 32 = Lit 1
      | otherwise = o

    -- If a >= b then the value of the `Max` expression can never be < b
    go o@(LT (Max (Lit a) _) (Lit b))
      | a >= b = Lit 0
      | otherwise = o

    -- every value of one side is below the other
    go (EVM.Types.LT a (Lit c))
      | possibleOnes a < c = Lit 1
      | lowerBound a >= c = Lit 0
    go (EVM.Types.LT (Lit c) b)
      | possibleOnes b <= c = Lit 0
      | lowerBound b > c = Lit 1

    -- overflow checks: x + c and x - c wrap exactly past these bounds
    go (EVM.Types.LT a (Add (Lit c) b)) | a == b, c /= 0 = lt a (Lit (0 - c))
    go (EVM.Types.LT (Add (Lit c) a) b) | a == b, c /= 0 = lt (Lit (maxLit - c)) a
    go (EVM.Types.LT a (Sub b (Lit c))) | a == b, c /= 0 = lt a (Lit c)
    go (EVM.Types.LT (Sub a (Lit c)) b) | a == b, c /= 0 = iszero (lt a (Lit c))
    -- rounding down to a multiple never goes above: x - x % c <= x (x % 0 is 0). Solidity's uintN
    -- version masks both sides: x = t & m, and (t - x % c) & m = x - x % c for m = 2^n - 1
    go (EVM.Types.LT a (Sub b (Mod a' _))) | a == b, a == a' = Lit 0
    go (EVM.Types.LT a@(And (Lit m) t) (And (Lit m') (Sub t' (Mod a' _))))
      | m == m', m .&. (m + 1) == 0, a == a', t == t' || a == t' = Lit 0
    go (EVM.Types.LT a b) | a == b = Lit 0
    go (SLT a b) | a == b = Lit 0

    -- normalize all comparisons in terms of (S)LT
    go (EVM.Types.GT a b) = lt b a
    go (EVM.Types.GEq a b) = iszero (lt a b)
    go (EVM.Types.LEq a b) = iszero (lt b a)
    go (SGT a b) = slt b a

    -- LT
    go (EVM.Types.LT _ (Lit 0)) = Lit 0
    go (EVM.Types.LT (Lit a) _) | a == maxLit = Lit 0
    go (EVM.Types.LT a (Lit 1)) = iszero a
    go (EVM.Types.LT a b) = lt a b

    -- SLT
    go (SLT _ (Lit a)) | a == minLitSigned = Lit 0
    go (SLT (Lit a) _) | a == maxLitSigned = Lit 0
    go (SLT a b) = slt a b

    -- Read a field from a packed word.
    go (And (Lit m) (Div x (Lit d)))
      | Just k <- log2W d, Just r <- packedField m k x = r
    go (And (Lit m) (SHR (Lit k) x))
      | k < 256, Just r <- packedField m (unsafeInto k) x = r

    -- Drop OR terms hidden by the mask without distributing it.
    go (And m@(Lit mask) x) | Just x' <- dropHidden mask x = EVM.Expr.and m x'
    go (SHR s@(Lit k) x) | k < 256, Just x' <- dropHidden (maxLit `shiftL` unsafeInto k) x = shr s x'
    go (SHL s@(Lit k) x) | k < 256, Just x' <- dropHidden (maxLit `shiftR` unsafeInto k) x = shl s x'

    -- address masking
    go (And (Lit 0xffffffffffffffffffffffffffffffffffffffff) a@(WAddr _)) = a

    -- literal addresses
    go (WAddr (LitAddr a)) = Lit $ into a

    -- Mod
    go (Mod _ (Lit 0)) = Lit 0
    go (Mod _ (Lit 1)) = Lit 0
    go (SMod _ (Lit 0)) = Lit 0
    go (SMod _ (Lit 1)) = Lit 0
    -- by a power of two, as bit operations, which solvers handle much better
    go (Mod a (Lit b)) | b > 1, popCount b == 1 = EVM.Expr.and (Lit (b - 1)) a
    go (Div a (Lit b)) | b > 1, popCount b == 1 = shr (Lit (fromIntegral (countTrailingZeros b))) a
    go (Mod a b) | a == b = Lit 0
    go (SMod a b) | a == b = Lit 0
    go (Mod (Lit 0) _) = Lit 0
    go (SMod (Lit 0) _) = Lit 0

    -- MulMod
    go (MulMod (Lit 0) _ _) = Lit 0
    go (MulMod _ (Lit 0) _) = Lit 0
    go (MulMod _ _ (Lit 0)) = Lit 0
    go (MulMod a b c) = mulmod a b c

    -- AddMod
    go (AddMod (Lit 0) a b) = Mod a b
    go (AddMod a (Lit 0) b) = Mod a b
    go (AddMod _ _ (Lit 0)) = Lit 0
    go (AddMod a b c) = addmod a b c

    -- masks and operands whose possible bits decide the result
    go (And a b)
      | possibleOnes a .&. possibleOnes b == 0 = Lit 0
    go (And (Lit m) b)
      | possibleOnes b .&. m == possibleOnes b = b
    go (Or (Lit m) b)
      | possibleOnes b .&. m == possibleOnes b = Lit m

    -- Triple And (must be before 3-way sort below)
    go (And (Lit a) (And (Lit b) c)) = And (EVM.Expr.and (Lit a) (Lit b)) c

    -- double add/sub.
    -- Notice that everything is done mod 2**256. So for example:
    -- (a-b)+c observes the same arithmetic equalities as we are used to
    --         in infinite integers. In fact, it can be re-written as:
    -- (a+(W256Max-b)+c), which is the same as:
    -- (a+c+(W256Max-b)), which is the same as:
    -- (a+(c-b))
    -- In other words, subtraction is just adding a much larger number.
    --    So 3-1 mod 6 = 3+(6-1) mod 6 = 3+5 mod 6 = 5+3 mod 6 = 2
    -- Notice: all Add is normalized, hence the 1st argument is
    --    expected to be Lit, if any. Hence `orig` needs to be the
    --    2nd argument for Add. However, Sub is not normalized
    -- add + sub NOTE: every combination of Sub is needed (2)
    go (Add (Lit x) (Sub (Lit y) orig)) = sub (Lit (x+y)) orig
    go (Add (Lit x) (Sub orig (Lit y))) = add (Lit (x-y)) orig
    -- sub + sub NOTE: every combination of Sub is needed (2x2)
    go (Sub (Lit x) (Sub (Lit y) orig)) = add (Lit (x-y)) orig
    go (Sub (Lit x) (Sub orig (Lit y))) = sub (Lit (x+y)) orig
    go (Sub (Sub (Lit x) orig) (Lit y)) = sub (Lit (x-y)) orig
    go (Sub (Sub orig (Lit x)) (Lit y)) = sub orig (Lit (x+y))
    -- sub + add NOTE: every combination of Sub is needed (2)
    go (Sub (Lit x) (Add (Lit y) orig)) = sub (Lit (x-y)) orig
    go (Sub (Add (Lit x) orig) (Lit y) ) = add (Lit (x-y)) orig

    -- an operand and its inverse cancel
    go (Add a (Sub b c)) | a == c = b
    go (Add (Sub b c) a) | a == c = b
    go (Sub a (Add b c))
      | a == b = sub (Lit 0) c
      | a == c = sub (Lit 0) b
    go (Sub a (Sub b c)) | a == b = c
    go (Xor a (Xor b c))
      | a == b = c
      | a == c = b
    go (Xor (Xor a b) c)
      | a == c = b
      | b == c = a
    go (Or a (Or b c))
      | a == b || a == c = EVM.Expr.or b c
    go (And a (And b c))
      | a == b || a == c = EVM.Expr.and b c
    go (Or a b) | b == EVM.Expr.not a || a == EVM.Expr.not b = Lit maxLit
    go (Xor a b) | b == EVM.Expr.not a || a == EVM.Expr.not b = Lit maxLit
    go (Add a b) | b == EVM.Expr.not a || a == EVM.Expr.not b = Lit maxLit
    -- collect literals out of a product
    go (Mul (Lit c) (Add (Lit d) x)) = add (Lit (c * d)) (mul (Lit c) x)

    -- Add+Add / Mul+Mul / Xor+Xor simplifications, taking
    --     advantage of associativity and commutativity
    -- Since Lit is smallest in the ordering, it will always be the first argument
    --     hence these will collect Lits. See `simp-assoc..` tests
    go (Add (Lit a) (Add (Lit b) x)) = add (Lit (a+b)) x
    go (Mul (Lit a) (Mul (Lit b) x)) = mul (Lit (a*b)) x
    go (Xor (Lit a) (Xor (Lit b) x)) = EVM.Expr.xor (Lit (Data.Bits.xor a b)) x
    go (Add (Add a b) c) = add (l !! 0) (add (l !! 1) (l !! 2))
      where l = sort [a, b, c]
    go (Add a (Add b c)) = add (l !! 0) (add (l !! 1) (l !! 2))
      where l = sort [a, b, c]
    go (Mul (Mul a b) c) = mul (l !! 0) (mul (l !! 1) (l !! 2))
      where l = sort [a, b, c]
    go (Mul a (Mul b c)) = mul (l !! 0) (mul (l !! 1) (l !! 2))
      where l = sort [a, b, c]
    go (Xor (Xor a b) c) = x (l !! 0) (x (l !! 1) (l !! 2))
      where l = sort [a, b, c]
            x = EVM.Expr.xor
    go (Xor a (Xor b c)) = x (l !! 0) (x (l !! 1) (l !! 2))
      where l = sort [a, b, c]
            x = EVM.Expr.xor
    go (Or (Or a b) c) = o (l !! 0) (o (l !! 1) (l !! 2))
      where l = sort [a, b, c]
            o = EVM.Expr.or
    go (Or a (Or b c)) = o (l !! 0) (o (l !! 1) (l !! 2))
      where l = sort [a, b, c]
            o = EVM.Expr.or
    go (And (And a b) c) = an (l !! 0) (an (l !! 1) (l !! 2))
      where l = sort [a, b, c]
            an = EVM.Expr.and
    go (And a (And b c)) = an (l !! 0) (an (l !! 1) (l !! 2))
      where l = sort [a, b, c]
            an = EVM.Expr.and

    -- addends common to both sides of a difference cancel
    go (Sub a b)
      | isAdd a || isAdd b, xs <- addends a, ys <- addends b, xs' <- xs \\ ys, length xs' < length xs
      = sub (sumOf xs') (sumOf (ys \\ xs))
      where
        isAdd = \case Add {} -> True; _ -> False
        addends = \case Add x y -> addends x <> addends y; x -> [x]
        sumOf [] = Lit 0
        sumOf zs = foldr1 add zs

    -- redundant add / sub
    go (Sub (Add a b) c)
      | a == c = b
      | b == c = a
      | otherwise = sub (add a b) c

    -- Order sub/add around
    go (Sub (Sub a b) c) = sub a (add b c)
    go (Sub a (Sub b c)) = add (sub a b) c

    -- Negation: ~x + 1 = 0 - x (two's complement)
    go (Add (Lit 1) (Not b)) = Sub (Lit 0) b
    go (Add (Lit c) (Not b)) = sub (Lit (c - 1)) b
    go (Sub (Lit c) (Not b)) = add (Lit (c + 1)) b

    -- add / sub identities
    go (Add a b)
      | b == (Lit 0) = a
      | a == (Lit 0) = b
      | otherwise = add a b
    go (Sub a b)
      | a == b = Lit 0
      | b == (Lit 0) = a
      | otherwise = sub a b

    -- XOR normalization
    go (Xor a b) | a == b = Lit 0
    go (Xor (Lit 0) a) = a
    go (Xor (Lit a) b) | a == maxLit = EVM.Expr.not b
    go (Xor a  b) = EVM.Expr.xor a b

    -- Not simplification
    go (EVM.Types.Not (EVM.Types.Not a)) = a
    -- not x is -x - 1
    go (Not (Add (Lit c) x)) = sub (Lit (complement c)) x
    go (Not (Sub (Lit c) x)) = add (Lit (complement c)) x
    go (Not (Xor (Lit c) x)) = EVM.Expr.xor (Lit (complement c)) x
    go (Not a) = EVM.Expr.not a

    -- EqByte
    go (EqByte a b) = eqByte a b

    -- SHL / SHR / SAR
    go (SHL (Lit a) x) | a < 256, possibleOnes x `shiftL` fromIntegral a == 0 = Lit 0
    go (SHR (Lit a) x) | a < 256, possibleOnes x `shiftR` fromIntegral a == 0 = Lit 0
    go (SHL (Lit a) _) | a >= 256 = Lit 0
    go (SHR (Lit a) _) | a >= 256 = Lit 0
    -- compose shifts by literals; past 256 the possibleOnes rules above already gave 0
    go (SHR (Lit n) (SHR (Lit m) x)) | n < 256, m < 256, n + m < 256 = shr (Lit (n + m)) x
    -- e.g. the selector out of a word 'readWordFromRuns' made of it and an argument
    go (SHR (Lit n) (Or a b)) | n < 256, isJust (maybeLitWordSimp a) || isJust (maybeLitWordSimp b) = EVM.Expr.or (shr (Lit n) a) (shr (Lit n) b)
    go (SHL (Lit n) (SHL (Lit m) x)) | n < 256, m < 256, n + m < 256 = shl (Lit (n + m)) x
    go (SAR (Lit n) (SAR (Lit m) x)) | n < 256, m < 256 = sar (Lit (Prelude.min 255 (n + m))) x
    go (SHL (Lit n) (SHR (Lit m) x)) | n < 256, m < 256, n /= m =
      EVM.Expr.and (Lit (shiftL maxLit (fromIntegral n)))
        (if n > m then shl (Lit (n - m)) x else shr (Lit (m - n)) x)
    go (SHR (Lit n) (SHL (Lit m) x)) | n < 256, m < 256, n /= m =
      EVM.Expr.and (Lit (shiftR maxLit (fromIntegral n)))
        (if n > m then shr (Lit (n - m)) x else shl (Lit (m - n)) x)
    go (SHL (Lit n) (SHR (Lit m) x)) -- zero out LSB
      | n == m && n < 256 = EVM.Expr.and (Lit (shiftL maxLit (fromIntegral n))) x
    go (SHR (Lit n) (SHL (Lit m) x)) -- zero out MSB
      | n == m && n < 256 = EVM.Expr.and (Lit (shiftR maxLit (fromIntegral n))) x
    go (SHL a v)
      | a == (Lit 0) = v
      | v == (Lit 0) = v
      | otherwise = shl a v
    go (SHR a v)
      | a == (Lit 0) = v
      | v == (Lit 0) = v
      | otherwise = shr a v
    go (SAR _ (Lit v)) | v == maxBound = Lit v
    go (SAR a v)
       | a == (Lit 0) = v
       | v == (Lit 0) = v
       | otherwise = sar a v
    go (CLZ v) = clz v

    -- Bitwise AND & OR. These MUST preserve bitwise equivalence
    go (And a (Or b _)) | a == b = a
    go (And a (Or _ b)) | a == b = a

    go (And a b)
      | a == b = a
      | b == (Not a) || a == (Not b) = Lit 0
      | a == (Lit 0) || b == (Lit 0) = Lit 0
      | a == (Lit maxLit) = b
      | b == (Lit maxLit) = a
      | otherwise = EVM.Expr.and a b
    go (Or a (And b _)) | a == b = a
    go (Or a (And _ b)) | a == b = a
    go (Or a b)
      | a == b = a
      | a == (Lit 0) = b
      | b == (Lit 0) = a
      | a == (Lit maxLit) || b == (Lit maxLit) = Lit maxLit
      | otherwise = EVM.Expr.or a b


    go (Max a b) | a == b = a
    go (Min a b) | a == b = a
    -- Some trivial min / max eliminations
    go (Max a b) = EVM.Expr.max a b
    go (Min a b) = case (a, b) of
                     (Lit 0, _) -> Lit 0
                     _ -> EVM.Expr.min a b


    -- Some trivial mul eliminations
    go (Mul a b) = case (a, b) of
                     (Lit 0, _) -> Lit 0
                     (Lit 1, _) -> b
                     (Lit v, _) | v == maxLit -> Sub (Lit 0) b
                     _ -> mul a b

    -- Some trivial (s)div eliminations
    go (Div (Lit 0) _) = Lit 0 -- divide 0 by anything (including 0) is zero in EVM
    go (Div _ (Lit 0)) = Lit 0 -- divide anything by 0 is zero in EVM
    go (Div a (Lit 1)) = a
    go (SDiv (Lit 0) _) = Lit 0 -- divide 0 by anything (including 0) is zero in EVM
    go (SDiv _ (Lit 0)) = Lit 0 -- divide anything by 0 is zero in EVM
    go (SDiv a (Lit 1)) = a
    -- NOTE: Div x x is NOT 1, because Div 0 0 is 0, not 1.

    --- Some trivial exp eliminations
    go (Exp _ (Lit 0)) = Lit 1 -- everything, including 0, to the power of 0 is 1
    go (Exp a (Lit 1)) = a -- everything, including 0, to the power of 1 is itself
    go (Exp (Lit 1) _) = Lit 1 -- 1 to any value (including 0) is 1
    -- NOTE: we can't simplify (Lit 0)^k. If k is 0 it's 1, otherwise it's 0.
    --       this is encoded in SMT.hs instead, via an SMT "ite"
    --
    -- A special pattern sometimes generated from Solidity that uses exponentiation to simulate bit shift.
    -- We can rewrite the exponentiation into a bit-shift under certain conditions.
    go (Exp (Lit 0x100) offset@(Mul (Lit a) (Mod _ (Lit b))))
      | a * b <= 32 && (maxWord256 `Prelude.div` a) > b = shl (mul (Lit 8) offset) (Lit 1)
    go (Exp (Lit 0x100) offset@(Mod _ (Lit 32))) = (shl (mul (Lit 8) offset)) (Lit 1)
    -- the same, for the masks that a modulo by a power of two becomes
    go (Exp (Lit 0x100) offset@(Mul (Lit a) (And (Lit m) _)))
      | a < 32 && m < 32 && a * m < 32 = shl (mul (Lit 8) offset) (Lit 1)
    go (Exp (Lit 0x100) offset@(And (Lit m) _)) | m < 32 = shl (mul (Lit 8) offset) (Lit 1)
    go (Exp (Lit 2) k) = shl k (Lit 1)
    go (Exp a b) = EVM.Expr.exp a b

    go (Div (Div x (Lit a)) (Lit b))
      | a /= 0, b /= 0 = if toInteger a * toInteger b > toInteger maxLit then Lit 0 else go (Div x (Lit (a * b)))
    -- scaling by literals: without overflow, a*x/b is (a/g)*x/(b/g)
    go (Div (Mul (Lit a) x) (Lit b))
      | a /= 0, g <- gcd a b, g > 1, upperWithBounds mempty x <= maxLit `Prelude.div` a
      = go (Div (go (Mul (Lit (a `Prelude.div` g)) x)) (Lit (b `Prelude.div` g)))

    -- simple div/mod/add/sub
    go (Div  o1 o2) = EVM.Expr.div  o1 o2
    go (SDiv o1 o2) = EVM.Expr.sdiv o1 o2
    go (Mod  o1 o2) = EVM.Expr.mod  o1 o2
    go (SMod o1 o2) = EVM.Expr.smod o1 o2

    go a = a


-- ** Prop Simplification ** -----------------------------------------------------------------------


simplifyProps :: [Prop] -> [Prop]
simplifyProps ps = if cannotBeSat then [PBool False] else simplified
  where
    simplified = untilFixpoint (map hashConsProp . goOne) (map hashConsProp ps)
    cannotBeSat = PBool False `elem` simplified || contradicts (shiftedBounds simplified)
    -- a term's bounds exclude each other, or every value its structure allows
    contradicts bs = any (\(Bounds l h _) -> l > h) bs || any (isNothing . wrapInterval bs) (Map.keys bs)
    goOne :: [Prop] -> [Prop]
    goOne = remRedundantProps . map simplifyProp . boundedCompares . boundedMasks . boundedScaling . boundedMulChecks . constPropagate . flattenProps


-- | Evaluate the provided proposition down to its most concrete result
-- Also simplifies the inner Expr, if it exists
simplifyProp :: Prop -> Prop
simplifyProp = fixp . hashConsProp
  where
    fixp prop =
      let new = hashConsProp (mapProp' go (simpInnerExpr prop))
      in if new == prop then prop else fixp new
    isBoolLike :: Expr EWord -> Bool
    isBoolLike = \case
      LT{} -> True
      SLT{} -> True
      Eq{} -> True
      IsZero{} -> True
      GT{} -> internalError "Should not encounter GT at this point!"
      LEq{} -> internalError "Should not encounter LEq at this point!"
      GEq{} -> internalError "Should not encounter GEq at this point!"
      _ -> False
    concWord :: Expr EWord -> Maybe W256
    concWord = \case
      Lit v -> Just v
      Keccak (ConcreteBuf bs) -> Just (keccak' bs)
      Add (Lit o) (Keccak (ConcreteBuf bs)) -> Just (o + keccak' bs)
      _ -> Nothing
    go :: Prop -> Prop

    -- Rewrite PGT/GEq to PLT/PLEq
    go (PGT a b) = PLT b a
    go (PGEq a b) = PLEq b a

    -- PLT/PLEq comparisons
    go (PLT  (Var _) (Lit 0)) = PBool False
    go (PLEq (Lit 0) _) = PBool True
    go (PLEq (WAddr _) (Lit 1461501637330902918203684832716283019655932542975)) = PBool True
    go (PLEq _ (Lit x)) | x == maxLit = PBool True
    go (PLT  (Lit val) (Var _)) | val == maxLit = PBool False
    go (PLEq (Var _) (Lit val)) | val == maxLit = PBool True
    go (PLT a b) | a == b = PBool False
    go (PLT (Lit l) (Lit r)) = PBool (l < r)
    go (PLEq a b) | a == b = PBool True
    go (PLEq (Lit l) (Lit r)) = PBool (l <= r)
    -- litToKeccak turns some literals back into concrete keccaks, so evaluate those here
    go (PLT a b) | Just l <- concWord a, Just r <- concWord b = PBool (l < r)
    go (PLEq a b) | Just l <- concWord a, Just r <- concWord b = PBool (l <= r)
    go (PEq (Lit l) b) | Just r <- concWord b = PBool (l == r)
    go (PEq a (Lit r)) | Just l <- concWord a = PBool (l == r)
    go (PLEq a (Max b _)) | a == b = PBool True
    go (PLEq a (Max _ b)) | a == b = PBool True
    go (PLEq (Sub a b) c) | a == c = PLEq b a
    go (PLEq a (Lit 0)) = peq (Lit 0) a
    go (PLT (Max (Lit a) b) (Lit c)) | a < c = PLT b (Lit c)

    -- overflow checks: x + c and x - c wrap exactly past these bounds
    go (PLT a (Add (Lit c) b)) | a == b, c /= 0 = PLT a (Lit (0 - c))
    go (PLEq a (Add (Lit c) b)) | a == b = PLEq a (Lit (maxLit - c))
    go (PLT (Add (Lit c) a) b) | a == b, c /= 0 = PLT (Lit (maxLit - c)) a
    go (PLEq (Add (Lit c) a) b) | a == b, c /= 0 = PLT (Lit (maxLit - c)) a
    go (PLT a (Sub b (Lit c))) | a == b, c /= 0 = PLT a (Lit c)
    go (PLEq a (Sub b (Lit c))) | a == b, c /= 0 = PLT a (Lit c)
    go (PLT (Sub a (Lit c)) b) | a == b, c /= 0 = PLEq (Lit c) a

    go (PLT a (Lit c)) | possibleOnes a < c = PBool True
    go (PLT (Lit c) b) | possibleOnes b <= c = PBool False
    go (PLEq a (Lit c)) | possibleOnes a <= c = PBool True
    go (PLEq (Lit c) b) | possibleOnes b < c = PBool False
    go (PLT a (Lit c)) | lowerBound a >= c = PBool False
    go (PLT (Lit c) b) | lowerBound b > c = PBool True
    go (PLEq a (Lit c)) | lowerBound a > c = PBool False
    go (PLEq (Lit c) b) | lowerBound b >= c = PBool True

    -- a comparison with an ITE with literal branches is a condition on its ITE
    go (PEq (Lit k) (ITE c (Lit a) (Lit b))) = onITE c (a == k) (b == k)
    go (PLT (Lit k) (ITE c (Lit a) (Lit b))) = onITE c (k < a) (k < b)
    go (PLT (ITE c (Lit a) (Lit b)) (Lit k)) = onITE c (a < k) (b < k)
    go (PLEq (Lit k) (ITE c (Lit a) (Lit b))) = onITE c (k <= a) (k <= b)
    go (PLEq (ITE c (Lit a) (Lit b)) (Lit k)) = onITE c (a <= k) (b <= k)
    -- with one literal branch, a case split on the condition
    go (PEq (Lit k) (ITE c (Lit a) f))
      | a == k = POr (PNeg (PEq (Lit 0) c)) (PEq (Lit k) f)
      | otherwise = PAnd (PEq (Lit 0) c) (PEq (Lit k) f)
    go (PEq (Lit k) (ITE c t (Lit b)))
      | b == k = POr (PEq (Lit 0) c) (PEq (Lit k) t)
      | otherwise = PAnd (PNeg (PEq (Lit 0) c)) (PEq (Lit k) t)

    go (PLT (Lit 0) e)
      | isBoolLike e = peq (Lit 1) e

    -- all possible simplifications for PLT and PLEq have to be covered by this point
    go p@(PLT {}) = p
    go p@(PLEq {}) = p

    go (PEq (Lit c) b) | c .&. complement (possibleOnes b) /= 0 = PBool False
    go (PEq (Lit c) (Add (Lit d) x)) = peq (Lit (c - d)) x
    go (PEq (Lit c) (Sub (Lit d) x)) = peq (Lit (d - c)) x
    go (PEq (Lit c) (Xor (Lit d) x)) = peq (Lit (Data.Bits.xor c d)) x
    go (PEq (Lit c) (Not x)) = peq (Lit (complement c)) x
    go (PEq (Lit c) (Mul (Lit k) x)) | odd k = peq (Lit (c * oddInverse k)) x
    go (PEq (Add (Lit c) x) (Add (Lit d) y)) = peq (add (Lit (c - d)) x) y
    go (PEq (Not a) (Not b)) = peq a b
    go (PEq (Lit 1) (Eq a b)) = peq a b
    go (PEq (Lit 1) (LT a b)) = PLT a b
    go (PEq (Lit 1) (IsZero e)) = PEq (Lit 0) e

    go (PEq (Lit 0) (IsZero e))
      | isBoolLike e = PEq (Lit 1) e
    go (PEq (Lit 0) (IsZero e)) = PNeg (PEq (Lit 0) e)
    go (PEq (Lit 0) (Eq a b)) = PNeg (peq a b)
    go (PEq (Lit 0) (LT a b)) = PLEq b a

    go (PEq (Lit a) (Keccak _)) | a < keccakMin || a > keccakMax = PBool False
    go (PEq (Keccak a) (Keccak b)) | keccakInputsDiffer a b = PBool False
    go (PEq (Lit 0) (Sub a b)) = peq a b
    go (PEq (Lit 0) (Or a b)) = peq (Lit 0) a `PAnd` peq (Lit 0) b
    go (PEq a1 (Add a2 y)) | a1 == a2 = peq (Lit 0) y
    -- the same check once y == 0 is ruled out: it then also says y is nonzero
    go (PEq (Lit c) (Div num y)) | c > 0, timesC c num y = PAnd (PNeg (PEq (Lit 0) y)) (PLEq y (Lit (maxLit `Prelude.div` c)))
    go (PEq l r) = peq l r

    -- (not p && b) || p is b || p, as in y == 0 || (y * c) / y == c once its second half is rewritten
    go (POr (PAnd (PNeg p) b) q) | p == q = POr b q
    go (POr q (PAnd (PNeg p) b)) | p == q = POr q b
    -- y <= k already holds when y == 0
    go (POr l@(PLEq y (Lit _)) (PEq (Lit 0) y')) | y == y' = l
    go (POr (PEq (Lit 0) y') l@(PLEq y (Lit _))) | y == y' = l

    go (POr (PLEq a1 (Lit b)) (PLEq (Lit c) a2)) | a1 == a2 && c == b+1 = PBool True

    -- negations
    go (PNeg (PBool b)) = PBool (Prelude.not b)
    go (PNeg (PNeg a)) = a
    go (PNeg (PGT a b)) = PLEq a b
    go (PNeg (PGEq a b)) = PLT a b
    go (PNeg (PLT a b)) = PLEq b a
    go (PNeg (PLEq a b)) = PLT b a
    go (PNeg (PAnd a b)) = POr (PNeg a) (PNeg b)
    go (PNeg (POr a b)) = PAnd (PNeg a) (PNeg b)
    go (PNeg (PEq (Lit 1) e))
      | isBoolLike e = PEq (Lit 0) e
    go (PNeg (PEq (Lit 0) e))
      | isBoolLike e = PEq (Lit 1) e

    -- And/Or
    go (PAnd (PBool l) (PBool r)) = PBool (l && r)
    go (PAnd (PBool False) _) = PBool False
    go (PAnd _ (PBool False)) = PBool False
    go (PAnd (PBool True) x) = x
    go (PAnd x (PBool True)) = x
    go (POr (PBool True) _) = PBool True
    go (POr _ (PBool True)) = PBool True
    go (POr (PBool l) (PBool r)) = PBool (l || r)
    go (POr x (PBool False)) = x
    go (POr (PBool False) x) = x

    -- Absoption rules
    go (PAnd a (POr b _)) | a == b = a
    go (PAnd a (POr _ b)) | a == b = a
    go (POr a (PAnd b _)) | a == b = a
    go (POr a (PAnd _ b)) | a == b = a

    -- Imply
    go (PImpl _ (PBool True)) = PBool True
    go (PImpl (PBool True) b) = b
    go (PImpl (PBool False) _) = PBool True
    go (PImpl a b) | a == b = PBool True


    go p = p

    -- also when c * (b * x) was folded into a * x
    -- num is c * y in simplified form, which may fold or distribute it
    timesC c num y = num == simplify (Mul (Lit c) y)

    onITE :: Expr EWord -> Bool -> Bool -> Prop
    onITE c t f
      | t == f = PBool t
      | t = PNeg (PEq (Lit 0) c)
      | otherwise = PEq (Lit 0) c

    -- Applies `simplify` to the inner part of a Prop, e.g.
    -- (PEq (Add (Lit 1) (Lit 2)) (Var "a")) becomes
    -- (PEq (Lit 3) (Var "a")
    simpInnerExpr :: Prop -> Prop
    -- rewrite everything as LEq or LT
    simpInnerExpr (PGEq a b) = simpInnerExpr (PLEq b a)
    simpInnerExpr (PGT a b) = simpInnerExpr (PLT b a)
    -- simplifies the inner expression
    simpInnerExpr (PEq a b) = PEq (simplify a) (simplify b)
    simpInnerExpr (PLT a b) = PLT (simplify a) (simplify b)
    simpInnerExpr (PLEq a b) = PLEq (simplify a) (simplify b)
    simpInnerExpr (PNeg a) = PNeg (simpInnerExpr a)
    simpInnerExpr (PAnd a b) = PAnd (simpInnerExpr a) (simpInnerExpr b)
    simpInnerExpr (POr a b) = POr (simpInnerExpr a) (simpInnerExpr b)
    simpInnerExpr (PImpl a b) = PImpl (simpInnerExpr a) (simpInnerExpr b)
    simpInnerExpr orig@(PBool _) = orig
    simpInnerExpr p@PCall {} = runIdentity $ mapPropChildrenM (Identity . simplify) p

-- Makes [PAnd a b] into [a,b]
flattenProps :: [Prop] -> [Prop]
flattenProps [] = []
flattenProps (a:ax) = case a of
  PAnd x1 x2 -> flattenProps [x1] ++ flattenProps [x2] ++ flattenProps ax
  x -> x:flattenProps ax

-- removes redundant (constant True/False) props
remRedundantProps :: [Prop] -> [Prop]
remRedundantProps p = nubOrd $ collapseFalse . filter (\x -> x /= PBool True) $ p
  where
    collapseFalse ps = if isJust $ find (== PBool False) ps then [PBool False] else ps


-- ** Conversions ** -------------------------------------------------------------------------------


litAddr :: Addr -> Expr EWord
litAddr = Lit . into

exprToAddr :: Expr EWord -> Maybe Addr
exprToAddr (Lit x) = Just (unsafeInto x)
exprToAddr _ = Nothing

-- TODO: make this smarter, probably we will need to use the solver here?
wordToAddr :: Expr EWord -> Maybe (Expr EAddr)
wordToAddr (Lit (W256 (Word256 (Word128 _ middle) lower))) =
  Just (LitAddr (Addr (Word160 (fromIntegral middle) lower)))
wordToAddr e = case (concKeccakSimpExpr e) of
  WAddr a -> Just a
  Lit a -> Just $ LitAddr (truncateToAddr a)
  _ -> Nothing

litCode :: BS.ByteString -> [Expr Byte]
litCode bs = fmap LitByte (BS.unpack bs)


-- ** Helpers ** -----------------------------------------------------------------------------------


-- Is the given expr a literal byte?
isLitByte :: Expr Byte -> Bool
isLitByte (LitByte _) = True
isLitByte _ = False

-- Is the given expr a literal word?
isLitWord :: Expr EWord -> Bool
isLitWord (Lit _) = True
isLitWord (WAddr (LitAddr _)) = True
isLitWord _ = False

isSuccess :: Expr End -> Bool
isSuccess = \case
  Success {} -> True
  _ -> False

isFailure :: Expr End -> Bool
isFailure = \case
  Failure {} -> True
  _ -> False

isPartial :: Expr End -> Bool
isPartial = \case
  Partial {} -> True
  _ -> False

isSymAddr :: Expr EAddr -> Bool
isSymAddr (SymAddr _) = True
isSymAddr _ = False

-- | Returns the byte at idx from the given word.
indexWord :: Expr EWord -> Expr EWord -> Expr Byte
-- Simplify masked reads:
--
--
--                reads across the mask boundary
--                return an abstract expression
--                            │
--                            │
--   reads outside of         │             reads over the mask read
--   the mask return 0        │             from the underlying word
--          │                 │                       │
--          │           ┌─────┘                       │
--          ▼           ▼                             ▼
--        ┌───┐       ┌─┬─┬─────────────────────────┬───┬──────────────┐
--        │   │       │ │ │                         │   │              │    mask
--        │   │       │ └─┼─────────────────────────┼───┼──────────────┘
--        │   │       │   │                         │   │
--    ┌───┼───┼───────┼───┼─────────────────────────┼───┼──────────────┐
--    │   │┼┼┼│       │┼┼┼│                         │┼┼┼│              │    w
--    └───┴───┴───────┴───┴─────────────────────────┴───┴──────────────┘
--   MSB                                                              LSB
--    ────────────────────────────────────────────────────────────────►
--    0                                                               31
--
--                    indexWord 0 reads from the MSB
--                    indexWord 31 reads from the LSB
--
indexWord i@(Lit idx) e@(And (Lit mask) w)
  -- a byte of the mask that keeps all or nothing of the word's byte
  | idx <= 31, maskByte == 0 = LitByte 0
  | idx <= 31, maskByte == 0xff = indexWord (Lit idx) w
  | idx <= 31 = IndexWord i e
  -- reads outside the range of the source word return 0
  | otherwise = LitByte 0
  where
    maskByte = shiftR mask (248 - unsafeInto idx * 8) .&. 0xff
-- a byte that one side of an or leaves zero comes from the other side
indexWord i@(Lit idx) (Or a b)
  | idx <= 31, zeroByte a = indexWord i b
  | idx <= 31, zeroByte b = indexWord i a
  where
    byteOf w = shiftR w (248 - unsafeInto idx * 8) .&. 0xff
    zeroByte = \case
      Lit w -> byteOf w == 0
      And (Lit m) _ -> byteOf m == 0
      _ -> False
-- Read a byte directly from the source of a non-wrapping word read.
indexWord (Lit idx) (ReadWord (Lit off) buf)
  | idx <= 31, off <= maxBound - 31 = readByte (Lit (off + idx)) buf
indexWord (Lit idx) (Lit w)
  | idx <= 31 = LitByte . fromIntegral $ shiftR w (248 - unsafeInto idx * 8)
  | otherwise = LitByte 0
indexWord (Lit idx) (JoinBytes zero        one        two       three
                               four        five       six       seven
                               eight       nine       ten       eleven
                               twelve      thirteen   fourteen  fifteen
                               sixteen     seventeen  eighteen  nineteen
                               twenty      twentyone  twentytwo twentythree
                               twentyfour  twentyfive twentysix twentyseven
                               twentyeight twentynine thirty    thirtyone)
  | idx == 0 = zero
  | idx == 1 = one
  | idx == 2 = two
  | idx == 3 = three
  | idx == 4 = four
  | idx == 5 = five
  | idx == 6 = six
  | idx == 7 = seven
  | idx == 8 = eight
  | idx == 9 = nine
  | idx == 10 = ten
  | idx == 11 = eleven
  | idx == 12 = twelve
  | idx == 13 = thirteen
  | idx == 14 = fourteen
  | idx == 15 = fifteen
  | idx == 16 = sixteen
  | idx == 17 = seventeen
  | idx == 18 = eighteen
  | idx == 19 = nineteen
  | idx == 20 = twenty
  | idx == 21 = twentyone
  | idx == 22 = twentytwo
  | idx == 23 = twentythree
  | idx == 24 = twentyfour
  | idx == 25 = twentyfive
  | idx == 26 = twentysix
  | idx == 27 = twentyseven
  | idx == 28 = twentyeight
  | idx == 29 = twentynine
  | idx == 30 = thirty
  | idx == 31 = thirtyone
  | otherwise = LitByte 0
indexWord idx w = IndexWord idx w


padByte :: Expr Byte -> Expr EWord
padByte (LitByte b) = Lit . bytesToW256 $ [b]
padByte b = joinBytes [b]

-- | Converts a list of bytes into a W256.
-- TODO: semantics if the input is too large?
bytesToW256 :: [Word8] -> W256
bytesToW256 = word . BS.pack

padBytesLeft :: Int -> [Expr Byte] -> [Expr Byte]
padBytesLeft n bs
  | length bs > n = Prelude.take n bs
  | length bs == n = bs
  | otherwise = padBytesLeft n (LitByte 0 : bs)

joinBytes :: [Expr Byte] -> Expr EWord
joinBytes bs
  | all isLitByte bs = Lit . bytesToW256 . (mapMaybe maybeLitByteSimp) $ bs
  | otherwise = let
      bytes = padBytesLeft 32 bs
    in JoinBytes
      (bytes !! 0)  (bytes !! 1)  (bytes !! 2)  (bytes !! 3)
      (bytes !! 4)  (bytes !! 5)  (bytes !! 6)  (bytes !! 7)
      (bytes !! 8)  (bytes !! 9)  (bytes !! 10) (bytes !! 11)
      (bytes !! 12) (bytes !! 13) (bytes !! 14) (bytes !! 15)
      (bytes !! 16) (bytes !! 17) (bytes !! 18) (bytes !! 19)
      (bytes !! 20) (bytes !! 21) (bytes !! 22) (bytes !! 23)
      (bytes !! 24) (bytes !! 25) (bytes !! 26) (bytes !! 27)
      (bytes !! 28) (bytes !! 29) (bytes !! 30) (bytes !! 31)

eqByte :: Expr Byte -> Expr Byte -> Expr EWord
eqByte (LitByte x) (LitByte y) = Lit $ if x == y then 1 else 0
eqByte x y = if x < y then EqByte x y else EqByte y x

min :: Expr EWord -> Expr EWord -> Expr EWord
min x y = normArgs Min Prelude.min x y

max :: Expr EWord -> Expr EWord -> Expr EWord
max (Lit 0) y = y
max x (Lit 0) = x
max x y = normArgs Max Prelude.max x y

-- | True if the given expression contains any node that satisfies the
-- input predicate
containsNode :: (forall a. Expr a -> Bool) -> Expr b -> Bool
containsNode p = getAny . foldExprOnce go (Any False)
  where
    go :: Expr a -> Any
    go node | p node  = Any True
    go _ = Any False

inRange :: Int -> Expr EWord -> Prop
inRange sz e = if sz == 256 then PBool True else PLEq e (Lit $ 2 ^ sz - 1)

data ConstState = ConstState
  { values :: Map.Map (Expr EWord) W256
  , lowerBounds :: Map.Map (Expr EWord) W256
  , upperBounds :: Map.Map (Expr EWord) W256
  , canBeSat :: Bool
  }
  deriving (Show, Eq)

-- | Performs constant propagation
constPropagate :: [Prop] -> [Prop]
constPropagate ps =
 let consts = collectConsts ps emptyState
 in if consts.canBeSat then substitute consts ps ++ fixVals consts
    else [PBool False]
  where
    -- Fixes the values of the constants. Their props were substituted away, so a pinned term's
    -- own subterms are substituted here. Not with a keccak in it: made concrete, it would drop out,
    -- and with it what the solver knows of that hash's preimage
    fixVals :: ConstState -> [Prop]
    fixVals cs = Map.foldrWithKey (\k v acc -> peq (Lit v) (inner cs k) : acc) [] cs.values
    inner cs k
      | all isVar (Map.keys cs.values) || containsNode (\case Keccak _ -> True; _ -> False) k = k
      | otherwise = runIdentity (mapChildrenM (Identity . mapExpr (subsTerm cs)) k)

    -- Substitutes the constants in the props.
    -- NOTE: will create PEq (Lit x) (Lit x) if x is a constant
    --       hence we need the fixVals function to add them back in
    substitute :: ConstState -> [Prop] -> [Prop]
    substitute cs ps2 = map (mapProp (if all isVar (Map.keys cs.values) then subsVar cs else subsTerm cs)) ps2
    isVar = \case Var _ -> True; _ -> False
    subsVar :: ConstState -> Expr a -> Expr a
    subsVar cs (Var v) = maybe (Var v) Lit (Map.lookup (Var v) cs.values)
    subsVar _ x = x
    -- any term known to be constant, e.g. the index @x % n@ a path picked a value for
    subsTerm :: ConstState -> Expr a -> Expr a
    subsTerm cs e = case asWordRefl e of
      Just Refl | Prelude.not (isLitWord e), Just x <- Map.lookup e cs.values -> Lit x
      _ -> e

    -- Collects all the constants in the given props, and sets canBeSat to False if UNSAT.
    -- Repeated until nothing changes: a disequality or disjunction is only checked against
    -- what is known when it is visited, which may come from a later prop.
    collectConsts ps2 startState =
      let next = execState (mapM go ps2) startState
      in if Prelude.not next.canBeSat || next == startState then next else collectConsts ps2 next
    emptyState = ConstState mempty mempty mempty True
    conflictState = ConstState mempty mempty mempty False
    conflict = put conflictState

    setExactValue :: Expr EWord -> W256 -> State ConstState ()
    setExactValue e v = do
      s <- get
      case Map.lookup e s.values of
        Just old -> when (old /= v) conflict
        _ -> put s { values = Map.insert e v s.values }

    updateLower :: Expr EWord -> W256 -> State ConstState ()
    updateLower a l = do
      s <- get
      let currentL = fromMaybe 0 (Map.lookup a s.lowerBounds)
          currentU = fromMaybe maxLit (Map.lookup a s.upperBounds)
          newL = Prelude.max currentL l
      if newL > currentU
        then conflict
        else put s { lowerBounds = Map.insert a newL s.lowerBounds }
      when (newL == currentU) $ setExactValue a newL

    updateUpper :: Expr EWord -> W256 -> State ConstState ()
    updateUpper a u = do
      s <- get
      let currentL = fromMaybe 0 (Map.lookup a s.lowerBounds)
          currentU = fromMaybe maxLit (Map.lookup a s.upperBounds)
          newU = Prelude.min currentU u
      if currentL > newU
        then conflict
        else put s { upperBounds = Map.insert a newU s.upperBounds }
      -- Check if equal to lower, then it's a constant
      when (currentL == newU) $ setExactValue a newU

    genericEq :: Expr EWord -> W256 -> State ConstState ()
    genericEq a v = do
      setExactValue a v
      updateLower a v
      updateUpper a v

    go :: Prop -> State ConstState ()
    go = \case
        -- signed inequalities
        PEq (Lit 1) term@(SLT a (Lit 0)) -> do
            genericEq term 1
            updateLower a minLitSigned
        PEq (Lit 1) term@(SLT (Lit 0) a) -> do
            genericEq term 1
            updateLower a 1
            updateUpper a maxLitSigned

        -- normal equality propagation
        PEq (Lit l) a -> genericEq a l
        PEq a (Lit l) -> genericEq a l

        PNeg (PEq (Lit l) a) -> do
          s <- get
          case Map.lookup a s.values of
            Just l2 -> when (l == l2) conflict
            Nothing -> pure ()
        PNeg (PEq a b@(Lit _)) -> go $ PNeg (PEq b a)

        -- inequalities (with overflow checks to prevent wraparound)
        -- PLT a (Lit b) means a < b, so a <= b-1
        PLT a (Lit b) ->
          if b == 0
            then conflict
            else updateUpper a (b - 1)
        -- PLT (Lit a) b means a < b, so b >= a+1
        PLT (Lit a) b ->
          if a == maxLit
            then conflict
            else updateLower b (a + 1)
        -- PLEq a (Lit b) means a <= b
        PLEq a (Lit b) -> updateUpper a b
        PLEq (Lit a) b -> updateLower b a
        -- PGT a (Lit b) means a > b, so a >= b+1
        PGT a (Lit b) ->
          if b == maxLit
            then conflict
            else updateLower a (b + 1)
        -- PGT (Lit a) b means a > b, so b <= a-1
        PGT (Lit a) b ->
          if a == 0
            then conflict
            else updateUpper b (a - 1)
        -- PGEq a (Lit b) means a >= b
        PGEq a (Lit b) -> updateLower a b
        PGEq (Lit a) b -> updateUpper b a

        PAnd a b -> do
          go a
          go b
        POr a b -> do
          s <- get
          let
            v1 = collectConsts [a] s
            v2 = collectConsts [b] s
          unless v1.canBeSat $ go b
          unless v2.canBeSat $ go a
        PBool False -> conflict
        _ -> pure ()

-- Concretize & simplify Keccak expressions until fixed-point.
concKeccakSimpExpr :: Expr a -> Expr a
concKeccakSimpExpr orig = untilFixpoint (simplifyNoLitToKeccak . (mapExprShared (static (HC.Rewrite concKeccakOnePass)))) (simplify orig)

-- Concretize Keccak in Props, but don't simplify
-- Needed because if it also simplified, we may not find some simplification errors, as
-- simplification would always be ON
concKeccakProps :: [Prop] -> [Prop]
concKeccakProps orig = untilFixpoint (map (hashConsProp . mapPropShared (static (HC.Rewrite concKeccakOnePass)))) (map hashConsProp orig)

-- As above, but also simplify, to fixedpoint
concKeccakSimpProps :: [Prop] -> [Prop]
concKeccakSimpProps orig = untilFixpoint (map hashConsProp . simplifyProps . map (mapPropShared (static (HC.Rewrite concKeccakOnePass)))) (map hashConsProp orig)

-- | Canonical props converge by pointer equality in 'untilFixpoint'; a structural '==' on
-- equal but separately built DAGs walks them as trees
hashConsProp :: Prop -> Prop
hashConsProp = runIdentity . mapPropChildrenM (Identity . HC.hashConsExpr)

-- Simplifies in case the input to the Keccak is of specific array/map format and
--            can be simplified into a concrete value
-- Turns (Keccak ConcreteBuf) into a Lit
concKeccakOnePass :: Expr a -> Expr a
concKeccakOnePass (Keccak (ConcreteBuf bs)) = Lit (keccak' bs)
concKeccakOnePass x = x

lhsConstHelper :: Expr a -> Maybe ()
lhsConstHelper = go
  where
    go :: Expr a -> Maybe ()
    go (Mul _ (Lit _)) = Nothing
    go (Add _ (Lit _)) = Nothing
    go (Min _ (Lit _)) = Nothing
    go (Max _ (Lit _)) = Nothing
    go (Eq _ (Lit _))  = Nothing
    go (And _ (Lit _)) = Nothing
    go (Or _ (Lit _))  = Nothing
    go (Xor _ (Lit _)) = Nothing
    go _ = Just ()

-- Commutative operators should have the constant on the LHS
checkLHSConstProp :: Prop -> Bool
checkLHSConstProp a = isJust $ mapPropM_ lhsConstHelper a

-- Commutative operators should have the constant on the LHS
checkLHSConst :: Expr a -> Bool
checkLHSConst a = isJust $ mapExprM_ lhsConstHelper a

maybeLitByteSimp :: Expr Byte -> Maybe Word8
maybeLitByteSimp (LitByte x) = Just x
maybeLitByteSimp e = case concKeccakSimpExpr e of
  LitByte x -> Just x
  _ -> Nothing

maybeLitWordSimp :: Expr EWord -> Maybe W256
maybeLitWordSimp (Lit w) = Just w
maybeLitWordSimp (WAddr (LitAddr w)) = Just (into w)
maybeLitWordSimp e = case concKeccakSimpExpr e of
  Lit w -> Just w
  WAddr (LitAddr w) -> Just (into w)
  _ -> Nothing

-- | Finds a subterm of @e@ with at most @limit@ possible values such that
-- substituting each of them makes @e@ concrete. The values come from the shape
-- of the subterm (e.g. @x mod n@, as in a jumptable indexed by the selector)
-- and from bounds that @props@ put on it (e.g. a length checked against a
-- maximum). Returns the subterm and, for each concrete value of @e@, the
-- subterm values that produce it.
enumerateViaSmallSubterm :: Int -> [Prop] -> Expr EWord -> Maybe ([Expr EWord], [(W256, [[W256]])])
enumerateViaSmallSubterm limit props e0 = listToMaybe $ mapMaybe tryAtoms (map pure candidates <> joint)
  where
    -- path conditions are stored simplified, so subterms only match the bounds
    -- on them once @e0@ is in the same normal form
    e = simplify e0
    bounds = propBounds props
    candidates = nubOrd $ foldExprOnce candidate [] e
    candidate :: Expr a -> [Expr EWord]
    candidate a = case asWord a of
      Just w | Prelude.not (isLitWord w), Just vs <- values w, length vs <= limit -> [w]
      _ -> []
    values :: Expr EWord -> Maybe [W256]
    values w = case (shapeRange w, Map.lookup w bounds) of
      (Nothing, Nothing) -> Nothing
      (sr, b) -> do
        let Bounds lb ub excl = fromMaybe (Bounds 0 maxLit mempty) b
            lb' = Prelude.max lb (maybe 0 fst sr)
            ub' = Prelude.min ub (maybe maxLit snd sr)
        if lb' > ub' then Just []
        else if ub' - lb' >= fromIntegral limit then Nothing
        else Just [v | v <- [lb' .. ub'], Prelude.not (Set.member v excl), shapeOk w v]
    shapeRange :: Expr EWord -> Maybe (W256, W256)
    shapeRange = \case
      Mod _ (Lit n) | n > 0 -> Just (0, n - 1)
      And (Lit m) _ -> Just (0, m)
      SHR (Lit k) _ | k < 256 -> Just (0, 2 ^ (256 - k) - 1)
      _ -> Nothing
    shapeOk :: Expr EWord -> W256 -> Bool
    shapeOk (And (Lit m) _) v = v .&. m == v
    shapeOk _ _ = True
    -- several atoms at once, e.g. the keys of a nested mapping slot. Each one's values cover its
    -- feasible ones, so all combinations cover the feasible assignments; correlated atoms only add
    -- infeasible combinations. None may occur in another, as substituting it would hide the other.
    joint =
      let sized = sortOn (length . snd) [(a, vs) | a <- candidates, Just vs <- [values a]]
          unnested = [a | (a, _) <- sized, Prelude.not (any (\(b, _) -> b /= a && containsNode (isTerm a) b) sized)]
      in [as | n <- [2 .. length unnested], let as = Prelude.take n unnested, combos as <= fromIntegral limit]
    combos :: [Expr EWord] -> Integer
    combos = product . map (maybe 0 (fromIntegral . length) . values)
    isTerm :: Expr EWord -> Expr a -> Bool
    isTerm a x = case asWordRefl x of
      Just Refl -> x == a
      _ -> False
    tryAtoms atoms = do
      vss <- mapM values atoms
      res <- mapM (\ks -> (,[ks]) <$> maybeLitWordSimp (foldr (\(a, k) -> mapExpr (subst a (Lit k))) e (zip atoms ks)))
        (sequence vss)
      pure (atoms, Map.toList $ Map.fromListWith (flip (++)) res)
    subst :: Expr EWord -> Expr EWord -> Expr a -> Expr a
    subst atom k x = case asWordRefl x of
      Just Refl | x == atom -> k
      _ -> x

-- | A subterm of @e@ with two possible values, an ITE between two literals or
-- a comparison, and @e@ with each of them in its place
splitLitIte :: Expr EWord -> Maybe (Expr EWord, [(W256, Expr EWord)])
splitLitIte e0 = do
  (atom, vs) <- listToMaybe $ foldExprOnce twoValued [] e
  pure (atom, [(v, simplify $ mapExpr (subst atom (Lit v)) e) | v <- vs])
  where
    e = simplify e0
    twoValued :: Expr a -> [(Expr EWord, [W256])]
    twoValued = \case
      x@(ITE _ (Lit a) (Lit b)) | a /= b -> [(x, [a, b])]
      x@(LT _ _) -> [(x, [0, 1])]
      x@(GT _ _) -> [(x, [0, 1])]
      x@(SLT _ _) -> [(x, [0, 1])]
      x@(SGT _ _) -> [(x, [0, 1])]
      x@(Eq _ _) -> [(x, [0, 1])]
      x@(IsZero _) -> [(x, [0, 1])]
      _ -> []
    subst :: Expr EWord -> Expr EWord -> Expr a -> Expr a
    subst atom k x = case asWordRefl x of
      Just Refl | x == atom -> k
      _ -> x

data Bounds = Bounds W256 W256 (Set.Set W256)

-- | Decides @x == (x * d) / d@, as in Solidity's checked-multiplication guard
-- @x == (x * d) / d || d == 0@ or in scaling by a literal and back, where the
-- bounds that @ps@ put on the subterms of @x@ and @d@ rule out overflow. The
-- props that give bounds are left alone, so the rewritten list is equivalent.
boundedMulChecks :: [Prop] -> [Prop]
boundedMulChecks ps = map (\p -> if Map.null (propBounds [p]) then go p else p) ps
  where
    bounds = chainedBounds ps
    -- top-down, so that a whole guard is matched before its equality
    go = \case
      POr (PEq a b) (PEq (Lit 0) d) | Just (_, d') <- noOverflow a b, d == d' -> PBool True
      POr (PEq (Lit 0) d) (PEq a b) | Just (_, d') <- noOverflow a b, d == d' -> PBool True
      -- without overflow, (x * d) / d is x, or 0 if d is 0
      PEq a b | Just (x, d) <- noOverflow a b -> POr (PNeg (PEq (Lit 0) d)) (PEq (Lit 0) x)
      PNeg a -> PNeg (go a)
      PAnd a b -> PAnd (go a) (go b)
      POr a b -> POr (go a) (go b)
      PImpl a b -> PImpl (go a) (go b)
      p -> p
    noOverflow :: Expr t -> Expr t -> Maybe (Expr EWord, Expr EWord)
    noOverflow a b = case (a, b) of
      (x, Div (Mul p q) d) | guarded x p q d -> Just (x, d)
      (Div (Mul p q) d, x) | guarded x p q d -> Just (x, d)
      _ -> Nothing
    guarded x p q d = ((p == x && q == d) || (p == d && q == x)) && fits (upper x) (upper d)
    fits u v = v == 0 || u <= maxLit `Prelude.div` v
    upper = upperWithBounds bounds

-- | Cancels common factors of the literals in @(a * x) / b@, as 'simplify'
-- does, where the bounds that the other props put on the subterms of @x@ rule
-- out overflow. One prop at a time, so the props each rewrite relies on are
-- still there and the rewritten list is equivalent.
boundedScaling :: [Prop] -> [Prop]
boundedScaling = go []
  where
    go done [] = reverse done
    go done (p : rest)
      | getAny (foldPropOnce (Any . isSite) mempty p) = go (mapProp (rewrite (chainedBounds (done <> rest))) p : done) rest
      | otherwise = go (p : done) rest
    isSite :: Expr a -> Bool
    isSite = \case
      Div (Mul (Lit _) _) (Lit _) -> True
      _ -> False
    rewrite :: Map.Map (Expr EWord) Bounds -> Expr a -> Expr a
    rewrite bs = \case
      Div (Mul (Lit a) x) (Lit b)
        | a /= 0, b /= 0, g <- gcd a b, g > 1, upperWithBounds bs x <= maxLit `Prelude.div` a
        -> Div (mul (Lit (a `Prelude.div` g)) x) (Lit (b `Prelude.div` g))
      e -> e

-- | Drops @m & x@ to 0 when the bounds of the other props leave @x@ none of the bits of
-- @m@, e.g. the tests of high bits of a tick bounded to a small range, and to @x@ when
-- they leave it only bits of @m@. One prop at a time, as in 'boundedScaling'.
boundedMasks :: [Prop] -> [Prop]
boundedMasks ps
  | Prelude.not (any (getAny . foldPropOnce (Any . isSite) mempty) ps) = ps
  | otherwise = go [] ps
  where
    go done [] = reverse done
    go done (p : rest)
      | getAny (foldPropOnce (Any . isSite) mempty p) = go (mapProp (rewrite (chainedBounds (done <> rest))) p : done) rest
      | otherwise = go (p : done) rest
    isSite :: Expr a -> Bool
    isSite = \case
      And (Lit _) x -> Prelude.not (isLitWord x)
      _ -> False
    rewrite :: Map.Map (Expr EWord) Bounds -> Expr a -> Expr a
    rewrite bs = \case
      -- only when the mask goes away: a narrowed mask, e.g. of an address, would hide it from other rules
      e@(And (Lit m) x)
        | ub <- upperWithBounds bs x, ub < maxLit, ones <- lowMask ub ->
          if m .&. ones == 0 then Lit 0 else if ones .&. complement m == 0 then x else e
      e -> e
    -- the bits a value at most ub can have set
    lowMask ub = if ub == 0 then 0 else maxLit `shiftR` countLeadingZeros ub

-- | Decides a comparison of a word with a literal that the bounds of the other props settle, e.g.
-- hevm's own clamp of a copy's source offset, which bounded calldata offsets never reach. One prop at
-- a time, as in 'boundedScaling'.
boundedCompares :: [Prop] -> [Prop]
boundedCompares ps
  | Prelude.not (any (getAny . foldPropOnce (Any . isSite) mempty) ps) = ps
  | otherwise = go [] ps
  where
    go done [] = reverse done
    go done (p : rest)
      | getAny (foldPropOnce (Any . isSite) mempty p) = go (mapProp (rewrite (chainedBounds (done <> rest))) p : done) rest
      | otherwise = go (p : done) rest
    isSite :: Expr a -> Bool
    isSite = \case
      LT (Lit _) x -> Prelude.not (isLitWord x)
      LT x (Lit _) -> Prelude.not (isLitWord x)
      _ -> False
    rewrite :: Map.Map (Expr EWord) Bounds -> Expr a -> Expr a
    rewrite bs = \case
      LT (Lit c) x | Prelude.not (isLitWord x), upperWithBounds bs x <= c -> Lit 0
      LT x (Lit c) | Prelude.not (isLitWord x), upperWithBounds bs x < c -> Lit 1
      e -> e

-- | 'propBounds', also through @t <= u@, a few steps deep
chainedBounds :: [Prop] -> Map.Map (Expr EWord) Bounds
chainedBounds ps = iterate (\m -> foldl through m chains) (shiftedBounds ps) !! 3
  where
    chains = [c | p <- ps, c <- case p of
                                  PLEq t u -> [(t, u, 0)]
                                  PLT t u -> [(t, u, 1)]
                                  _ -> []]
    through m (t, u, k)
      | ub <- upperWithBounds m u, ub < maxLit, ub >= k, Prelude.not (isLitWord t)
      = Map.alter (Just . (\(Bounds lb ub' ex) -> Bounds lb (Prelude.min ub' (ub - k)) ex) . fromMaybe (Bounds 0 maxLit mempty)) t m
      | otherwise = m

-- | An upper bound on a word, from its structure and the bounds @bs@ put on its
-- subterms, looking a few levels deep
upperWithBounds :: Map.Map (Expr EWord) Bounds -> Expr EWord -> W256
upperWithBounds bs t0 = case wrapInterval bs t0 of
  -- no value satisfies the bounds, so any bound holds
  Nothing -> 0
  Just (a, b) | a <= b -> Prelude.min b (structural t0)
  _ -> structural t0
  where
    structural = go (8 :: Int)
    go 0 t = known t
    go d t = Prelude.min (known t) $ let r = go (d - 1) in case t of
      Add a b -> let x = r a; y = r b in if x <= maxLit - y then x + y else maxLit
      Mul a b -> let x = r a; y = r b in if y == 0 || x <= maxLit `Prelude.div` y then x * y else maxLit
      -- dividing by 0 gives 0, so a quotient or remainder is at most the dividend
      Div a (Lit c) | c > 0 -> r a `Prelude.div` c
      Div a _ -> r a
      Mod a (Lit c) | c > 0 -> Prelude.min (c - 1) (r a)
      Mod a _ -> r a
      Min a b -> Prelude.min (r a) (r b)
      Max a b -> Prelude.max (r a) (r b)
      ITE _ a b -> Prelude.max (r a) (r b)
      _ -> maxLit
    known t = Prelude.min (possibleOnes t) (maybe maxLit (\(Bounds _ ub _) -> ub) (Map.lookup t bs))

-- | The values of a word as an interval that may wrap past 2^256: @Just (a, b)@ is
-- @[a, b]@ if @a <= b@, otherwise @[a, max] ∪ [0, b]@, and @Nothing@ is no value, when
-- the bounds contradict. Small signed values are such intervals, e.g. @-101 + (y % 201)@,
-- which the bounds on the word can cut to one side.
wrapInterval :: Map.Map (Expr EWord) Bounds -> Expr EWord -> Maybe (W256, W256)
wrapInterval bs = go (6 :: Int)
  where
    full = (0, maxLit)
    go 0 t = withBounds t full
    go d t = withBounds t =<< case t of
      Lit x -> Just (x, x)
      Mod _ (Lit n) | n > 0 -> Just (0, n - 1)
      Add (Lit c) x -> go (d - 1) x <&> \case
        i | i == full -> full
        (a, b) -> (a + c, b + c)
      Sub (Lit c) x -> go (d - 1) x <&> \case
        i | i == full -> full
        (a, b) -> (c - b, c - a)
      Sub x (Lit c) -> go (d - 1) x <&> \case
        i | i == full -> full
        (a, b) -> (a - c, b - c)
      SEx (Lit k) x | k < 31 -> go (d - 1) x <&> \case
        i@(a, b) | fitsSigned k a b -> i
        _ -> let half = signedHalf k in (negate half, half - 1)
      _ -> Just full
    -- every value is in [-2^(n-1), 2^(n-1)) for n = 8 (k + 1) bits, where sign extension keeps it
    fitsSigned k a b = let half = signedHalf k in a + half <= b + half && b + half <= 2 * half - 1
    signedHalf k = 2 ^ (8 * (unsafeInto k + 1 :: Int) - 1) :: W256
    withBounds t i@(a, b) = case Map.lookup t bs of
      Nothing -> Just i
      Just (Bounds l h _)
        | l > h -> Nothing
        | a <= b -> nonEmpty (Prelude.max a l) (Prelude.min b h)
        | h < a -> nonEmpty l (Prelude.min h b)
        | l > b -> nonEmpty (Prelude.max l a) h
        | otherwise -> Just (l, h)
    nonEmpty a b = if a <= b then Just (a, b) else Nothing

-- | Interval and excluded values that @props@ put on word subterms.
propBounds :: [Prop] -> Map.Map (Expr EWord) Bounds
propBounds = directBounds

-- | 'propBounds', also moved through @c + x@, @c - x@ and @~x@. For rewriting and pruning
-- only: enumerating small subterms with them forks loops into many more paths.
shiftedBounds :: [Prop] -> Map.Map (Expr EWord) Bounds
shiftedBounds ps = shiftBounds (shiftBounds (directBounds ps))

-- | Moves the interval of @c + x@, @c - x@ or @~x@ to @x@. The moved interval may wrap
-- past 2^256, when @x@ is in @[a, max] ∪ [0, b]@: then the side the other bounds of @x@
-- rule out is dropped, as Solidity's signed range checks need, e.g. @2^255 - k <= 2^255 + x@.
shiftBounds :: Map.Map (Expr EWord) Bounds -> Map.Map (Expr EWord) Bounds
shiftBounds m = Map.foldlWithKey' shiftOne m m
  where
    shiftOne :: Map.Map (Expr EWord) Bounds -> Expr EWord -> Bounds -> Map.Map (Expr EWord) Bounds
    shiftOne acc t (Bounds l h _)
      | l == 0 && h == maxLit = acc
      | otherwise = case t of
          Add (Lit c) x -> narrow acc x (l - c) (h - c)
          Sub (Lit c) x -> narrow acc x (c - h) (c - l)
          Not x -> narrow acc x (complement h) (complement l)
          _ -> acc
    narrow acc x a b
      | isLitWord x = acc
      | otherwise =
        let Bounds xlo xhi ex = Map.findWithDefault (Bounds 0 maxLit mempty) x acc
            narrowed
              | a <= b = Just (Bounds (Prelude.max xlo a) (Prelude.min xhi b) ex)
              | xhi < a = Just (Bounds xlo (Prelude.min xhi b) ex)
              | xlo > b = Just (Bounds (Prelude.max xlo a) xhi ex)
              | otherwise = Nothing
        in maybe acc (\bx -> Map.insert x bx acc) narrowed

directBounds :: [Prop] -> Map.Map (Expr EWord) Bounds
directBounds = foldl go mempty
  where
    upd t f = Map.alter (Just . f . fromMaybe (Bounds 0 maxLit mempty)) t
    eqTo t c = upd t (\(Bounds lb ub ex) -> Bounds (Prelude.max lb c) (Prelude.min ub c) ex)
    notEq t c = upd t (\(Bounds lb ub ex) -> Bounds lb ub (Set.insert c ex))
    atMost t c = upd t (\(Bounds lb ub ex) -> Bounds lb (Prelude.min ub c) ex)
    atLeast t c = upd t (\(Bounds lb ub ex) -> Bounds (Prelude.max lb c) ub ex)
    go m = \case
      PAnd a b -> go (go m a) b
      PEq (Lit c) t | Prelude.not (isLitWord t) -> eqTo t c m
      PEq t (Lit c) | Prelude.not (isLitWord t) -> eqTo t c m
      PEq (Lit 0) (Xor (Lit c) t) -> eqTo t c m
      PEq (Lit 0) (Xor t (Lit c)) -> eqTo t c m
      PNeg (PEq (Lit c) t) | Prelude.not (isLitWord t) -> notEq t c m
      PNeg (PEq t (Lit c)) | Prelude.not (isLitWord t) -> notEq t c m
      PNeg (PEq (Lit 0) (Xor (Lit c) t)) -> notEq t c m
      PNeg (PEq (Lit 0) (Xor t (Lit c))) -> notEq t c m
      PLEq t (Lit c) -> atMost t c m
      PLT t (Lit c) | c > 0 -> atMost t (c - 1) m
      PLEq (Lit c) t -> atLeast t c m
      PLT (Lit c) t | c < maxLit -> atLeast t (c + 1) m
      _ -> m

-- | e with every occurrence of the word c replaced by 0
zeroing :: Expr EWord -> Expr a -> Expr a
zeroing c = substWord c (Lit 0)

-- | e with every occurrence of the word t replaced by r
substWord :: Expr EWord -> Expr EWord -> Expr a -> Expr a
substWord t r = mapExpr $ \e -> case asWordRefl e of
  Just Refl | e == t -> r
  _ -> e

-- | The bits that props of the form @0 == e@ force to zero, per word: from a mask, a left shift
-- and an or of such terms. Rewritten with what it states, such a prop would state nothing.
knownZeroBits :: [Prop] -> Map.Map (Expr EWord) W256
knownZeroBits = Map.fromListWith (.|.) . concatMap fromProp
  where
    fromProp :: Prop -> [(Expr EWord, W256)]
    fromProp = \case
      PEq (Lit 0) x -> zero maxBound x
      PEq x (Lit 0) -> zero maxBound x
      _ -> []
    -- the bits of mask m of x are zero
    zero :: W256 -> Expr EWord -> [(Expr EWord, W256)]
    zero m = \case
      Or a b -> zero m a <> zero m b
      And (Lit k) x -> zero (m .&. k) x
      SHL (Lit n) x | n < 256 -> zero (shiftR m (unsafeInto n)) x
      Lit _ -> []
      x -> [(x, m) | m /= 0]

-- | The bytes of a JoinBytes, most significant first
joinedBytes :: Expr EWord -> Maybe [Expr Byte]
joinedBytes (JoinBytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                       b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) =
  Just [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
joinedBytes _ = Nothing

-- | Where a bit of a word comes from: a constant, a bit of another word, or more than one word
data BitSrc = BitConst Bool | BitOf (Expr EWord) Int | BitMixed
  deriving (Eq, Ord)

-- | A word built of masks, shifts by constants, ors, and adds, as an or of masked shifts of the
-- words its bits come from, sorted. Two such words with the same bits become the same term,
-- however each was built. A bit from more than one word is fine as long as a mask clears it.
bitFieldForm :: Expr EWord -> Expr EWord
bitFieldForm = bitFieldFormWith mempty

-- | 'bitFieldForm', with the bits of some words known to be zero, see 'knownZeroBits'
bitFieldFormWith :: Map.Map (Expr EWord) W256 -> Expr EWord -> Expr EWord
bitFieldFormWith zeros e
  | isBitOp e, srcs <- evalState (bitSources (8 :: Int) e) mempty, BitMixed `V.notElem` srcs, srcs /= atom e = rebuild srcs
  | otherwise = e
  where
    isBitOp = \case
      And {} -> True; Or {} -> True; Add {} -> True; SHL (Lit _) _ -> True; SHR (Lit _) _ -> True
      JoinBytes {} -> True
      _ -> False
    atom x = case Map.lookup x zeros of
      Just m -> V.generate 256 (\i -> if testBit m i then BitConst False else BitOf x i)
      Nothing -> V.generate 256 (BitOf x)
    -- memoized: each of a JoinBytes' 32 bytes can come from the same word
    bitSources :: Int -> Expr EWord -> State (Map.Map (Int, Expr EWord) (Vector BitSrc)) (Vector BitSrc)
    bitSources depth x
      | depth == 0 = pure (atom x)
      | otherwise = gets (Map.lookup (depth, x)) >>= \case
          Just v -> pure v
          Nothing -> do
            v <- sources
            modify' (Map.insert (depth, x) v)
            pure v
      where
        sources = case x of
          Lit w -> pure $ V.generate 256 (BitConst . testBit w)
          And a b -> V.zipWith andBit <$> inner a <*> inner b
          Or a b -> V.zipWith orBit <$> inner a <*> inner b
          Add a b -> addBits <$> inner a <*> inner b
          SHL (Lit n) a -> inner a <&> \v -> V.generate 256 (\i -> if unsafeInto i < n then BitConst False else v V.! (i - unsafeInto n))
          SHR (Lit n) a -> inner a <&> \v -> V.generate 256 (\i -> if n >= 256 || unsafeInto i + n > 255 then BitConst False else v V.! (i + unsafeInto n))
          -- its first byte is the most significant
          _ | Just bytes <- joinedBytes x, Just bs <- mapM byteBits bytes -> V.concat . reverse <$> sequence bs
            | otherwise -> pure (atom x)
        inner = bitSources (depth - 1)
        -- the 8 bits of a byte, least significant first
        byteBits = \case
          LitByte b -> Just . pure $ V.generate 8 (BitConst . testBit b)
          IndexWord (Lit k) w | k <= 31 -> Just $ V.slice (248 - 8 * unsafeInto k) 8 <$> inner w
          _ -> Nothing
    andBit (BitConst False) _ = BitConst False
    andBit _ (BitConst False) = BitConst False
    andBit (BitConst True) y = y
    andBit y (BitConst True) = y
    andBit y z = if y == z then y else BitMixed
    orBit (BitConst True) _ = BitConst True
    orBit _ (BitConst True) = BitConst True
    orBit (BitConst False) y = y
    orBit y (BitConst False) = y
    orBit y z = if y == z then y else BitMixed
    -- below the lowest bit both sides may set, no carry: an or. From there on, anything
    addBits a b = case V.findIndex id (V.zipWith (\y z -> y /= BitConst False && z /= BitConst False) a b) of
      Nothing -> V.zipWith orBit a b
      Just k -> V.imap (\i y -> if i < k then y else BitMixed) (V.zipWith orBit a b)
    rebuild :: Vector BitSrc -> Expr EWord
    rebuild srcs = case consts <> fields of
        [] -> Lit 0
        ts -> foldr1 Or ts
      where
        c = foldl' (\acc i -> if srcs V.! i == BitConst True then setBit acc i else acc) (0 :: W256) [0 .. 255]
        consts = [Lit c | c /= 0]
        groups = Map.fromListWith (flip (<>)) [((src, i - j), [i]) | (i, BitOf src j) <- zip [0 ..] (V.toList srcs)]
        fields = [field src sh (foldl' setBit (0 :: W256) is) | ((src, sh), is) <- Map.toList groups]
        field src sh mask
          | sh == 0, mask == maxBound = src
          | otherwise = And (Lit mask) (shifted src sh)
        shifted src sh
          | sh == 0 = src
          | sh > 0 = SHL (Lit (unsafeInto sh)) src
          | otherwise = SHR (Lit (unsafeInto (negate sh))) src

asWordRefl :: Expr a -> Maybe (a :~: EWord)
asWordRefl e = case exprType e of
  WordRep -> Just Refl
  _ -> Nothing

asWord :: Expr a -> Maybe (Expr EWord)
asWord x = (\Refl -> x) <$> asWordRefl x

maybeLitAddrSimp :: Expr EAddr -> Maybe Addr
maybeLitAddrSimp (LitAddr a) = Just a
maybeLitAddrSimp e = case concKeccakSimpExpr e of
  LitAddr a -> Just a
  _ -> Nothing

maybeConcStoreSimp :: Expr Storage -> Maybe (LMap.Map W256 W256)
maybeConcStoreSimp (ConcreteStore s) = Just s
maybeConcStoreSimp e = case concKeccakSimpExpr e of
  ConcreteStore s -> Just s
  _ -> Nothing

{- |
   Module: EVM.Rules
   Description: Simplifier rules as data

   'EVM.Rules.TH' compiles a table into the pattern match that "EVM.Expr" runs,
   and @test/EVM/LeanExport.hs@ prints it as Lean statements.
-}
module EVM.Rules
  ( Rel(..), RelOp(..)
  , (.*), (./), (.%), (.+), (.-)
  , (.<=), (.<), (.=), (.!=)
  , Rule(..), Table(..), tables
  , iszeroRules, iteRules, eqLitRules, eqRules, overflowRules, ltSelfRules, compareRules
  , sexRules, modRules, modSelfRules, collectRules, sumRules, addSubRules
  , shiftOutRules, shiftRules, xorNotRules, andOrRules, mulDivRules, expRules
  , isLitVar
  ) where

import Prelude hiding (LT, GT)

import Data.Text (Text)

import EVM.Types hiding ((.<=), (.<))

data Rel = Rel RelOp (Expr EWord) (Expr EWord)

data RelOp = Le | Lt | Eql | Ne

-- tighter than (<>) and (:), so that premises need no parentheses
infixl 9 .*, ./, .%
infixl 8 .+, .-
infix 7 .<=, .<, .=, .!=

(.*), (./), (.%), (.+), (.-) :: Expr EWord -> Expr EWord -> Expr EWord
(.*) = Mul
(./) = Div
(.%) = Mod
(.+) = Add
(.-) = Sub

(.<=), (.<), (.=), (.!=) :: Expr EWord -> Expr EWord -> Rel
(.<=) = Rel Le
(.<) = Rel Lt
(.=) = Rel Eql
(.!=) = Rel Ne

-- | Rewrites @lhs@ to @rhs@ when @side@, which is about literals only, holds. A
-- variable that occurs twice in @lhs@ has to match equal terms.
data Rule = Rule
  { name :: String
  , lhs  :: Expr EWord
  , side :: [Rel]
  , rhs  :: Expr EWord
  }

-- | The first rule of a table that matches is the one that applies.
data Table = Table
  { name  :: String
  , rules :: [Rule]
  }

-- | Variables that match only literals. Any other variable matches any term.
isLitVar :: Text -> Bool
isLitVar = (`elem` ["k", "l", "m"])

-- | PROVEN IN LEAN. After any change here, run @test/scripts/lean-export.sh@ and
-- fix the proofs in @lean/Hevm/Rules/Proofs.lean@, or CI fails.
tables :: [Table]
tables =
  [ iszeroRules, iteRules, eqLitRules, eqRules, overflowRules, ltSelfRules, compareRules
  , sexRules, modRules, modSelfRules, collectRules, sumRules, addSubRules
  , shiftOutRules, shiftRules, xorNotRules, andOrRules, mulDivRules, expRules
  ]

iszeroRules :: Table
iszeroRules = Table "iszero"
  [ Rule "not3"   (IsZero (IsZero (IsZero a))) [] (IsZero a)
  , Rule "not2Lt" (IsZero (IsZero (LT a b)))   [] (LT a b)
  , Rule "not2Eq" (IsZero (IsZero (Eq a b)))   [] (Eq a b)
  , Rule "not2"   (IsZero (IsZero a))          [] (LT (Lit 0) a)
  , Rule "xor"    (IsZero (Xor a b))           [] (Eq a b)
  , Rule "sub"    (IsZero (Sub a b))           [] (Eq a b)
  , Rule "or"     (IsZero (Or a b))            [] (And (IsZero a) (IsZero b))
  , Rule "addLit" (IsZero (Add k a))           [] (Eq (Sub (Lit 0) k) a)
  , Rule "not"    (IsZero (Not a))             [] (Eq maxWord a)
  , Rule "mulOdd" (IsZero (Mul k a))           [k .% Lit 2 .= Lit 1] (IsZero a)
  ]

-- | For path merging
iteRules :: Table
iteRules = Table "ite"
  [ Rule "false"    (ITE (Lit 0) a b)        []            b
  , Rule "true"     (ITE k a b)              [k .!= Lit 0] a
  , Rule "same"     (ITE c a a)              []            a
  , Rule "iszero"   (ITE (IsZero c) a b)     []            (ITE c b a)
  , Rule "zeroOne"  (ITE c (Lit 0) (Lit 1))  []            (IsZero c)
  , Rule "oneZero"  (ITE c (Lit 1) (Lit 0))  []            (IsZero (IsZero c))
  , Rule "nestThen" (ITE c (ITE c a b) d)    []            (ITE c a d)
  , Rule "nestElse" (ITE c a (ITE c b d))    []            (ITE c a d)
  -- the condition is nonzero in the then branch and zero in the else branch,
  -- as in the short-circuit of Solidity's && and ||
  , Rule "thenIsZero" (ITE c (IsZero c) a)   []            (ITE c (Lit 0) a)
  , Rule "elseIsZero" (ITE c a (IsZero c))   []            (ITE c a (Lit 1))
  , Rule "elseCond"   (ITE c a c)            []            (ITE c a (Lit 0))
  ]

-- | Cancel injective operations
eqLitRules :: Table
eqLitRules = Table "eqLit"
  [ Rule "add" (Eq k (Add l a)) [] (Eq (Sub k l) a)
  , Rule "sub" (Eq k (Sub l a)) [] (Eq (Sub l k) a)
  , Rule "xor" (Eq k (Xor l a)) [] (Eq (Xor k l) a)
  , Rule "not" (Eq k (Not a))   [] (Eq (Not k) a)
  ]

eqRules :: Table
eqRules = Table "eq"
  [ Rule "addAdd"    (Eq (Add k a) (Add l b)) []        (Eq (Add (Sub k l) a) b)
  , Rule "notNot"    (Eq (Not a) (Not b))     []        (Eq a b)
  , Rule "addLeft"   (Eq a (Add a b))         []        (IsZero b)
  , Rule "addRight"  (Eq a (Add b a))         []        (IsZero b)
  , Rule "subLeft"   (Eq a (Sub a b))         []        (IsZero b)
  , Rule "litSame"   (Eq k k)                 []        (Lit 1)
  , Rule "litDiffer" (Eq k l)                 [k .!= l] (Lit 0)
  , Rule "zeroSub"   (Eq (Lit 0) (Sub a b))   []        (Eq a b)
  , Rule "zeroXor"   (Eq (Lit 0) (Xor a b))   []        (Eq a b)
  , Rule "leftAdd"   (Eq (Add a b) a)         []        (IsZero b)
  , Rule "rightAdd"  (Eq (Add b a) a)         []        (IsZero b)
  , Rule "leftSub"   (Eq (Sub a b) a)         []        (IsZero b)
  ]

-- | Overflow checks: a + k and a - k wrap exactly past these bounds
overflowRules :: Table
overflowRules = Table "overflow"
  [ Rule "ltAdd" (LT a (Add k a)) [k .!= Lit 0] (LT a (Sub (Lit 0) k))
  , Rule "addLt" (LT (Add k a) a) [k .!= Lit 0] (LT (Sub maxWord k) a)
  , Rule "ltSub" (LT a (Sub a k)) [k .!= Lit 0] (LT a k)
  , Rule "subLt" (LT (Sub a k) a) [k .!= Lit 0] (IsZero (LT a k))
  -- rounding down to a multiple never goes above: a - a % b <= a (a % 0 is 0)
  , Rule "roundDown" (LT a (Sub a (Mod a b))) [] (Lit 0)
  ]

ltSelfRules :: Table
ltSelfRules = Table "ltSelf"
  [ Rule "lt"  (LT a a)  [] (Lit 0)
  , Rule "slt" (SLT a a) [] (Lit 0)
  -- normalize all comparisons in terms of (S)LT
  , Rule "gt"  (GT a b)  [] (LT b a)
  , Rule "geq" (GEq a b) [] (IsZero (LT a b))
  , Rule "leq" (LEq a b) [] (IsZero (LT b a))
  , Rule "sgt" (SGT a b) [] (SLT b a)
  ]

compareRules :: Table
compareRules = Table "compare"
  [ Rule "ltZero" (LT a (Lit 0))  [] (Lit 0)
  , Rule "maxLt"  (LT maxWord a)  [] (Lit 0)
  , Rule "ltOne"  (LT a (Lit 1))  [] (IsZero a)
  , Rule "sltMin" (SLT a minSigned) [] (Lit 0)
  , Rule "maxSlt" (SLT maxSigned a) [] (Lit 0)
  ]

sexRules :: Table
sexRules = Table "sex"
  [ Rule "twice" (SEx a (SEx a b)) [] (SEx a b)
  , Rule "zero" (SEx a (Lit 0)) [] (Lit 0)
  ]

modRules :: Table
modRules = Table "mod"
  [ Rule "zero" (Mod a (Lit 0)) [] (Lit 0)
  , Rule "one" (Mod a (Lit 1)) [] (Lit 0)
  , Rule "szero" (SMod a (Lit 0)) [] (Lit 0)
  , Rule "sone" (SMod a (Lit 1)) [] (Lit 0)
  ]

modSelfRules :: Table
modSelfRules = Table "modSelf"
  [ Rule "mod" (Mod a a) [] (Lit 0)
  , Rule "smod" (SMod a a) [] (Lit 0)
  , Rule "zeroMod" (Mod (Lit 0) a) [] (Lit 0)
  , Rule "zeroSmod" (SMod (Lit 0) a) [] (Lit 0)
  , Rule "mulmodL" (MulMod (Lit 0) a b) [] (Lit 0)
  , Rule "mulmodR" (MulMod a (Lit 0) b) [] (Lit 0)
  , Rule "mulmodZero" (MulMod a b (Lit 0)) [] (Lit 0)
  ]

-- | Collect literals, which come first in a commutative operation, and cancel inverses
collectRules :: Table
collectRules = Table "collect"
  [ Rule "andAnd" (And k (And l a)) [] (And (And k l) a)
  , Rule "addSubLit" (Add k (Sub l a)) [] (Sub (Add k l) a)
  , Rule "addSub" (Add k (Sub a l)) [] (Add (Sub k l) a)
  , Rule "subSubLit" (Sub k (Sub l a)) [] (Add (Sub k l) a)
  , Rule "subSub" (Sub k (Sub a l)) [] (Sub (Add k l) a)
  , Rule "litSubSub" (Sub (Sub k a) l) [] (Sub (Sub k l) a)
  , Rule "subLits" (Sub (Sub a k) l) [] (Sub a (Add k l))
  , Rule "subAdd" (Sub k (Add l a)) [] (Sub (Sub k l) a)
  , Rule "addSubR" (Sub (Add k a) l) [] (Add (Sub k l) a)
  , Rule "addCancelR" (Add a (Sub b a)) [] b
  , Rule "addCancelL" (Add (Sub b a) a) [] b
  , Rule "subAddL" (Sub a (Add a b)) [] (Sub (Lit 0) b)
  , Rule "subAddR" (Sub a (Add b a)) [] (Sub (Lit 0) b)
  , Rule "subSubSelf" (Sub a (Sub a b)) [] b
  , Rule "xorCancel1" (Xor a (Xor a b)) [] b
  , Rule "xorCancel2" (Xor a (Xor b a)) [] b
  , Rule "xorCancel3" (Xor (Xor a b) a) [] b
  , Rule "xorCancel4" (Xor (Xor b a) a) [] b
  , Rule "orDup1" (Or a (Or a b)) [] (Or a b)
  , Rule "orDup2" (Or a (Or b a)) [] (Or b a)
  , Rule "andDup1" (And a (And a b)) [] (And a b)
  , Rule "andDup2" (And a (And b a)) [] (And b a)
  , Rule "orNot" (Or a (Not a)) [] maxWord
  , Rule "notOr" (Or (Not a) a) [] maxWord
  , Rule "xorNot" (Xor a (Not a)) [] maxWord
  , Rule "notXor" (Xor (Not a) a) [] maxWord
  , Rule "addNot" (Add a (Not a)) [] maxWord
  , Rule "notAdd" (Add (Not a) a) [] maxWord
  , Rule "mulAdd" (Mul k (Add l a)) [] (Add (Mul k l) (Mul k a))
  , Rule "addAdd" (Add k (Add l a)) [] (Add (Add k l) a)
  , Rule "mulMul" (Mul k (Mul l a)) [] (Mul (Mul k l) a)
  , Rule "xorXor" (Xor k (Xor l a)) [] (Xor (Xor k l) a)
  ]

sumRules :: Table
sumRules = Table "sum"
  [ Rule "cancelL" (Sub (Add a b) a) [] b
  , Rule "cancelR" (Sub (Add b a) a) [] b
  ]

addSubRules :: Table
addSubRules = Table "addSub"
  [ Rule "subSubL" (Sub (Sub a b) c) [] (Sub a (Add b c))
  , Rule "subSubR" (Sub a (Sub b c)) [] (Add (Sub a b) c)
  -- ~a + 1 is 0 - a (two's complement)
  , Rule "addNot" (Add k (Not a)) [] (Sub (Sub k (Lit 1)) a)
  , Rule "subNot" (Sub k (Not a)) [] (Add (Add k (Lit 1)) a)
  , Rule "addZero" (Add a (Lit 0)) [] a
  , Rule "zeroAdd" (Add (Lit 0) a) [] a
  ]

shiftOutRules :: Table
shiftOutRules = Table "shiftOut"
  [ Rule "shl" (SHL k a) [Lit 256 .<= k] (Lit 0)
  , Rule "shr" (SHR k a) [Lit 256 .<= k] (Lit 0)
  , Rule "shrShr" (SHR k (SHR l a)) [k .< Lit 256, l .< Lit 256, k .+ l .< Lit 256] (SHR (Add k l) a)
  ]

shiftRules :: Table
shiftRules = Table "shift"
  [ Rule "shlShl" (SHL k (SHL l a)) [k .< Lit 256, l .< Lit 256, k .+ l .< Lit 256] (SHL (Add k l) a)
  , Rule "sarSar" (SAR k (SAR l a)) [k .< Lit 256, l .< Lit 256] (SAR (Min (Lit 255) (Add k l)) a)
  , Rule "shlShrMore" (SHL k (SHR l a)) [k .< Lit 256, l .< Lit 256, l .< k] (And (SHL k maxWord) (SHL (Sub k l) a))
  , Rule "shlShrLess" (SHL k (SHR l a)) [k .< Lit 256, l .< Lit 256, k .< l] (And (SHL k maxWord) (SHR (Sub l k) a))
  , Rule "shrShlMore" (SHR k (SHL l a)) [k .< Lit 256, l .< Lit 256, l .< k] (And (SHR k maxWord) (SHR (Sub k l) a))
  , Rule "shrShlLess" (SHR k (SHL l a)) [k .< Lit 256, l .< Lit 256, k .< l] (And (SHR k maxWord) (SHL (Sub l k) a))
  , Rule "shlShr" (SHL k (SHR k a)) [k .< Lit 256] (And (SHL k maxWord) a)
  , Rule "shrShl" (SHR k (SHL k a)) [k .< Lit 256] (And (SHR k maxWord) a)
  , Rule "shlBy0" (SHL (Lit 0) a) [] a
  , Rule "shl0" (SHL a (Lit 0)) [] (Lit 0)
  , Rule "shrBy0" (SHR (Lit 0) a) [] a
  , Rule "shr0" (SHR a (Lit 0)) [] (Lit 0)
  , Rule "sarMax" (SAR a maxWord) [] maxWord
  , Rule "sarBy0" (SAR (Lit 0) a) [] a
  , Rule "sar0" (SAR a (Lit 0)) [] (Lit 0)
  ]

-- | Xor and Not. "EVM.Expr" tries it after 'collectRules'.
xorNotRules :: Table
xorNotRules = Table "xorNot"
  [ Rule "same"    (Xor a a)         [] (Lit 0)
  , Rule "zeroXor" (Xor (Lit 0) a)   [] a
  , Rule "maxXor"  (Xor maxWord a)   [] (Not a)
  , Rule "notNot"  (Not (Not a))     [] a
  -- not a is -a - 1
  , Rule "notAdd"  (Not (Add k a))   [] (Sub (Not k) a)
  , Rule "notSub"  (Not (Sub k a))   [] (Add (Not k) a)
  , Rule "notXor"  (Not (Xor k a))   [] (Xor (Not k) a)
  ]

andOrRules :: Table
andOrRules = Table "andOr"
  [ Rule "andOr1"  (And a (Or a b))  [] a
  , Rule "andOr2"  (And a (Or b a))  [] a
  , Rule "andSame" (And a a)         [] a
  , Rule "andNot"  (And a (Not a))   [] (Lit 0)
  , Rule "notAnd"  (And (Not a) a)   [] (Lit 0)
  , Rule "zeroAnd" (And (Lit 0) a)   [] (Lit 0)
  , Rule "andZero" (And a (Lit 0))   [] (Lit 0)
  , Rule "maxAnd"  (And maxWord a)   [] a
  , Rule "andMax"  (And a maxWord)   [] a
  , Rule "orAnd1"  (Or a (And a b))  [] a
  , Rule "orAnd2"  (Or a (And b a))  [] a
  , Rule "orSame"  (Or a a)          [] a
  , Rule "zeroOr"  (Or (Lit 0) a)    [] a
  , Rule "orZero"  (Or a (Lit 0))    [] a
  , Rule "maxOr"   (Or maxWord a)    [] maxWord
  , Rule "orMax"   (Or a maxWord)    [] maxWord
  ]

mulDivRules :: Table
mulDivRules = Table "mulDiv"
  [ Rule "maxSame"  (Max a a)          [] a
  , Rule "minSame"  (Min a a)          [] a
  , Rule "zeroMin"  (Min (Lit 0) a)    [] (Lit 0)
  , Rule "zeroMul"  (Mul (Lit 0) a)    [] (Lit 0)
  , Rule "oneMul"   (Mul (Lit 1) a)    [] a
  , Rule "maxMul"   (Mul maxWord a)    [] (Sub (Lit 0) a)
  -- NOTE: Div a a is NOT 1, because Div 0 0 is 0
  , Rule "zeroDiv"  (Div (Lit 0) a)    [] (Lit 0)
  , Rule "divZero"  (Div a (Lit 0))    [] (Lit 0)
  , Rule "divOne"   (Div a (Lit 1))    [] a
  , Rule "zeroSdiv" (SDiv (Lit 0) a)   [] (Lit 0)
  , Rule "sdivZero" (SDiv a (Lit 0))   [] (Lit 0)
  , Rule "sdivOne"  (SDiv a (Lit 1))   [] a
  , Rule "divDivBig" (Div (Div a k) l) [l .!= Lit 0, maxWord ./ l .< k] (Lit 0)
  , Rule "divDiv"   (Div (Div a k) l)  [k .!= Lit 0, l .!= Lit 0, k .<= maxWord ./ l] (Div a (Mul k l))
  ]

expRules :: Table
expRules = Table "exp"
  [ Rule "zero"    (Exp a (Lit 0))     [] (Lit 1)
  , Rule "one"     (Exp a (Lit 1))     [] a
  -- NOTE: Exp 0 a is 1 if a is 0, and 0 otherwise. SMT.hs encodes that as an ite
  , Rule "oneExp"  (Exp (Lit 1) a)     [] (Lit 1)
  -- exponentiation by Solidity that simulates a bit shift
  , Rule "mulMod"  (byteShift (Mul k (Mod a l))) [k .!= Lit 0, k .* l .<= Lit 32, l .< maxWord ./ k]
      (shift (Mul k (Mod a l)))
  , Rule "mod"     (byteShift (Mod a (Lit 32))) [] (shift (Mod a (Lit 32)))
  -- the same, for the masks that a modulo by a power of two becomes
  , Rule "mulAnd"  (byteShift (Mul k (And l a))) [k .< Lit 32, l .< Lit 32, k .* l .< Lit 32]
      (shift (Mul k (And l a)))
  , Rule "and"     (byteShift (And l a)) [l .< Lit 32] (shift (And l a))
  , Rule "two"     (Exp (Lit 2) a)     [] (SHL a (Lit 1))
  ]
  where
    byteShift = Exp (Lit 256)
    shift offset = SHL (Mul (Lit 8) offset) (Lit 1)

maxWord, minSigned, maxSigned :: Expr EWord
maxWord = Lit maxBound
minSigned = Lit (2 ^ (255 :: Int))
maxSigned = Lit (2 ^ (255 :: Int) - 1)

a, b, c, d, k, l :: Expr EWord
a = Var "a"; b = Var "b"; c = Var "c"; d = Var "d"
k = Var "k"; l = Var "l"

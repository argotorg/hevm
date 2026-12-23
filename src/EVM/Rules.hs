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
  , propTables, orderRules, boundRules, iteOrderRules, propEqRules, propLogicRules
  , isLitVar, isPropVar, propVar, propVarName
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
data Rule t = Rule
  { name :: String
  , lhs  :: t
  , side :: [Rel]
  , rhs  :: t
  }

-- | The first rule of a table that matches is the one that applies.
data Table t = Table
  { name  :: String
  , rules :: [Rule t]
  }

-- | Variables that match only literals. Any other variable matches any term.
isLitVar :: Text -> Bool
isLitVar = (`elem` ["k", "l", "m"])

-- | PROVEN IN LEAN. After any change here, run @test/scripts/lean-export.sh@ and
-- fix the proofs in @lean/Hevm/Rules/Proofs.lean@, or CI fails.
tables :: [Table (Expr EWord)]
tables =
  [ iszeroRules, iteRules, eqLitRules, eqRules, overflowRules, ltSelfRules, compareRules
  , sexRules, modRules, modSelfRules, collectRules, sumRules, addSubRules
  , shiftOutRules, shiftRules, xorNotRules, andOrRules, mulDivRules, expRules
  ]

iszeroRules :: Table (Expr EWord)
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
iteRules :: Table (Expr EWord)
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
eqLitRules :: Table (Expr EWord)
eqLitRules = Table "eqLit"
  [ Rule "add" (Eq k (Add l a)) [] (Eq (Sub k l) a)
  , Rule "sub" (Eq k (Sub l a)) [] (Eq (Sub l k) a)
  , Rule "xor" (Eq k (Xor l a)) [] (Eq (Xor k l) a)
  , Rule "not" (Eq k (Not a))   [] (Eq (Not k) a)
  ]

eqRules :: Table (Expr EWord)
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
  , Rule "same" (Eq a a) [] (Lit 1)
  , Rule "zero" (Eq (Lit 0) a) [] (IsZero a)
  ]

-- | Overflow checks: a + k and a - k wrap exactly past these bounds
overflowRules :: Table (Expr EWord)
overflowRules = Table "overflow"
  [ Rule "maxGeq" (LT (Max k a) l) [l .<= k] (Lit 0)
  , Rule "maxLt"  (LT (Max k a) l) [k .< l]  (LT a l)
  , Rule "ltAdd" (LT a (Add k a)) [k .!= Lit 0] (LT a (Sub (Lit 0) k))
  , Rule "addLt" (LT (Add k a) a) [k .!= Lit 0] (LT (Sub maxWord k) a)
  , Rule "ltSub" (LT a (Sub a k)) [k .!= Lit 0] (LT a k)
  , Rule "subLt" (LT (Sub a k) a) [k .!= Lit 0] (IsZero (LT a k))
  -- rounding down to a multiple never goes above: a - a % b <= a (a % 0 is 0)
  , Rule "roundDown" (LT a (Sub a (Mod a b))) [] (Lit 0)
  ]

ltSelfRules :: Table (Expr EWord)
ltSelfRules = Table "ltSelf"
  [ Rule "lt"  (LT a a)  [] (Lit 0)
  , Rule "slt" (SLT a a) [] (Lit 0)
  -- normalize all comparisons in terms of (S)LT
  , Rule "gt"  (GT a b)  [] (LT b a)
  , Rule "geq" (GEq a b) [] (IsZero (LT a b))
  , Rule "leq" (LEq a b) [] (IsZero (LT b a))
  , Rule "sgt" (SGT a b) [] (SLT b a)
  ]

compareRules :: Table (Expr EWord)
compareRules = Table "compare"
  [ Rule "ltZero" (LT a (Lit 0))  [] (Lit 0)
  , Rule "maxLt"  (LT maxWord a)  [] (Lit 0)
  , Rule "ltOne"  (LT a (Lit 1))  [] (IsZero a)
  , Rule "sltMin" (SLT a minSigned) [] (Lit 0)
  , Rule "maxSlt" (SLT maxSigned a) [] (Lit 0)
  ]

sexRules :: Table (Expr EWord)
sexRules = Table "sex"
  [ Rule "twice" (SEx a (SEx a b)) [] (SEx a b)
  , Rule "zero" (SEx a (Lit 0)) [] (Lit 0)
  ]

modRules :: Table (Expr EWord)
modRules = Table "mod"
  [ Rule "zero" (Mod a (Lit 0)) [] (Lit 0)
  , Rule "one" (Mod a (Lit 1)) [] (Lit 0)
  , Rule "szero" (SMod a (Lit 0)) [] (Lit 0)
  , Rule "sone" (SMod a (Lit 1)) [] (Lit 0)
  ]

modSelfRules :: Table (Expr EWord)
modSelfRules = Table "modSelf"
  [ Rule "mod" (Mod a a) [] (Lit 0)
  , Rule "smod" (SMod a a) [] (Lit 0)
  , Rule "zeroMod" (Mod (Lit 0) a) [] (Lit 0)
  , Rule "zeroSmod" (SMod (Lit 0) a) [] (Lit 0)
  , Rule "mulmodL" (MulMod (Lit 0) a b) [] (Lit 0)
  , Rule "mulmodR" (MulMod a (Lit 0) b) [] (Lit 0)
  , Rule "mulmodZero" (MulMod a b (Lit 0)) [] (Lit 0)
  , Rule "addmodL"    (AddMod (Lit 0) a b) [] (Mod a b)
  , Rule "addmodR"    (AddMod a (Lit 0) b) [] (Mod a b)
  , Rule "addmodZero" (AddMod a b (Lit 0)) [] (Lit 0)
  ]

-- | Collect literals, which come first in a commutative operation, and cancel inverses
collectRules :: Table (Expr EWord)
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

sumRules :: Table (Expr EWord)
sumRules = Table "sum"
  [ Rule "cancelL" (Sub (Add a b) a) [] b
  , Rule "cancelR" (Sub (Add b a) a) [] b
  ]

addSubRules :: Table (Expr EWord)
addSubRules = Table "addSub"
  [ Rule "subSubL" (Sub (Sub a b) c) [] (Sub a (Add b c))
  , Rule "subSubR" (Sub a (Sub b c)) [] (Add (Sub a b) c)
  -- ~a + 1 is 0 - a (two's complement)
  , Rule "addNot" (Add k (Not a)) [] (Sub (Sub k (Lit 1)) a)
  , Rule "subNot" (Sub k (Not a)) [] (Add (Add k (Lit 1)) a)
  , Rule "addZero" (Add a (Lit 0)) [] a
  , Rule "zeroAdd" (Add (Lit 0) a) [] a
  , Rule "subSame" (Sub a a) [] (Lit 0)
  , Rule "subZero" (Sub a (Lit 0)) [] a
  ]

shiftOutRules :: Table (Expr EWord)
shiftOutRules = Table "shiftOut"
  [ Rule "shl" (SHL k a) [Lit 256 .<= k] (Lit 0)
  , Rule "shr" (SHR k a) [Lit 256 .<= k] (Lit 0)
  , Rule "shrShr" (SHR k (SHR l a)) [k .< Lit 256, l .< Lit 256, k .+ l .< Lit 256] (SHR (Add k l) a)
  ]

shiftRules :: Table (Expr EWord)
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
xorNotRules :: Table (Expr EWord)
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

andOrRules :: Table (Expr EWord)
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

mulDivRules :: Table (Expr EWord)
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

expRules :: Table (Expr EWord)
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

-- | Variables of a proposition table that match any proposition
isPropVar :: Text -> Bool
isPropVar = (`elem` ["p", "q"])

propVar :: Text -> Prop
propVar v = PEq (Var v) (Var v)

propVarName :: Prop -> Maybe Text
propVarName = \case
  PEq (Var v) (Var w) | v == w -> Just v
  _ -> Nothing

-- | PROVEN IN LEAN, like 'tables'.
propTables :: [Table Prop]
propTables = [orderRules, boundRules, iteOrderRules, propEqRules, propLogicRules]

orderRules :: Table Prop
orderRules = Table "order"
  [ Rule "gt"      (PGT a b)          [] (PLT b a)
  , Rule "geq"     (PGEq a b)         [] (PLEq b a)
  , Rule "ltZero"  (PLT a (Lit 0))    [] (PBool False)
  , Rule "zeroLeq" (PLEq (Lit 0) a)   [] (PBool True)
  , Rule "leqMax"  (PLEq a maxWord)   [] (PBool True)
  , Rule "maxLt"   (PLT maxWord a)    [] (PBool False)
  , Rule "ltSelf"  (PLT a a)          [] (PBool False)
  , Rule "leqSelf" (PLEq a a)         [] (PBool True)
  , Rule "litLt"   (PLT k l)  [k .< l]   (PBool True)
  , Rule "litGeq"  (PLT k l)  [l .<= k]  (PBool False)
  , Rule "litLeq"  (PLEq k l) [k .<= l]  (PBool True)
  , Rule "litGt"   (PLEq k l) [l .< k]   (PBool False)
  ]

boundRules :: Table Prop
boundRules = Table "bound"
  [ Rule "leqMaxL"  (PLEq a (Max a b)) [] (PBool True)
  , Rule "leqMaxR"  (PLEq a (Max b a)) [] (PBool True)
  , Rule "subLeq"   (PLEq (Sub a b) a) [] (PLEq b a)
  , Rule "leqZero"  (PLEq a (Lit 0))   [] (PEq (Lit 0) a)
  , Rule "maxLitLt" (PLT (Max k a) l)  [k .< l] (PLT a l)
  -- overflow checks: x + c and x - c wrap exactly past these bounds
  , Rule "ltAdd"    (PLT a (Add k a))  [k .!= Lit 0] (PLT a (Sub (Lit 0) k))
  , Rule "leqAdd"   (PLEq a (Add k a)) [] (PLEq a (Sub maxWord k))
  , Rule "addLt"    (PLT (Add k a) a)  [k .!= Lit 0] (PLT (Sub maxWord k) a)
  , Rule "addLeq"   (PLEq (Add k a) a) [k .!= Lit 0] (PLT (Sub maxWord k) a)
  , Rule "ltSub"    (PLT a (Sub a k))  [k .!= Lit 0] (PLT a k)
  , Rule "leqSub"   (PLEq a (Sub a k)) [k .!= Lit 0] (PLT a k)
  , Rule "subLt"    (PLT (Sub a k) a)  [k .!= Lit 0] (PLEq k a)
  ]

-- | A comparison with an ITE with literal branches is a condition on its ITE.
-- With one literal branch, it is a case split on the condition.
iteOrderRules :: Table Prop
iteOrderRules = Table "iteOrder" $ concat
  [ onITE "eqIte"  (PEq k)           (k .=)          (k .!=)
  , onITE "ltIte"  (PLT k)           (k .<)          (.<= k)
  , onITE "iteLt"  (\x -> PLT x k)   (.< k)          (k .<=)
  , onITE "leqIte" (PLEq k)          (k .<=)         (.< k)
  , onITE "iteLeq" (\x -> PLEq x k)  (.<= k)         (k .<)
  , [ Rule "eqThen"    (PEq k (ITE c k a)) []        (POr (PNeg (PEq (Lit 0) c)) (PEq k a))
    , Rule "eqNotThen" (PEq k (ITE c l a)) [l .!= k] (PAnd (PEq (Lit 0) c) (PEq k a))
    , Rule "eqElse"    (PEq k (ITE c a k)) []        (POr (PEq (Lit 0) c) (PEq k a))
    , Rule "eqNotElse" (PEq k (ITE c a l)) [l .!= k] (PAnd (PNeg (PEq (Lit 0) c)) (PEq k a))
    ]
  , [ Rule ("ltBool" <> n) (PLT (Lit 0) e) [] (PEq (Lit 1) e) | (n, e) <- comparisons ]
  ]
  where
    onITE n compareWith holds fails =
      [ Rule (n <> "Both") match [holds l, holds m] (PBool True)
      , Rule (n <> "None") match [fails l, fails m] (PBool False)
      , Rule (n <> "Then") match [holds l, fails m] (PNeg (PEq (Lit 0) c))
      , Rule (n <> "Else") match [fails l, holds m] (PEq (Lit 0) c)
      ]
      where match = compareWith (ITE c l m)

-- | The operations that only give 0 or 1
comparisons :: [(String, Expr EWord)]
comparisons = [("Lt", LT a b), ("Slt", SLT a b), ("Eq", Eq a b), ("IsZero", IsZero a)]

propEqRules :: Table Prop
propEqRules = Table "propEq" $
  [ Rule "add"       (PEq k (Add l a))         [] (PEq (Sub k l) a)
  , Rule "sub"       (PEq k (Sub l a))         [] (PEq (Sub l k) a)
  , Rule "xor"       (PEq k (Xor l a))         [] (PEq (Xor k l) a)
  , Rule "not"       (PEq k (Not a))           [] (PEq (Not k) a)
  , Rule "addAdd"    (PEq (Add k a) (Add l b)) [] (PEq (Add (Sub k l) a) b)
  , Rule "notNot"    (PEq (Not a) (Not b))     [] (PEq a b)
  , Rule "oneEq"     (PEq (Lit 1) (Eq a b))    [] (PEq a b)
  , Rule "oneLt"     (PEq (Lit 1) (LT a b))    [] (PLT a b)
  , Rule "oneIsZero" (PEq (Lit 1) (IsZero a))  [] (PEq (Lit 0) a)
  ] <>
  [ Rule ("zeroIsZero" <> n) (PEq (Lit 0) (IsZero e)) [] (PEq (Lit 1) e) | (n, e) <- comparisons ] <>
  [ Rule "zeroIsZero" (PEq (Lit 0) (IsZero a)) [] (PNeg (PEq (Lit 0) a))
  , Rule "zeroEq"    (PEq (Lit 0) (Eq a b))    [] (PNeg (PEq a b))
  , Rule "zeroLt"    (PEq (Lit 0) (LT a b))    [] (PLEq b a)
  , Rule "zeroSub"   (PEq (Lit 0) (Sub a b))   [] (PEq a b)
  , Rule "zeroOr"    (PEq (Lit 0) (Or a b))    [] (PAnd (PEq (Lit 0) a) (PEq (Lit 0) b))
  , Rule "selfAdd"   (PEq a (Add a b))         [] (PEq (Lit 0) b)
  ]

propLogicRules :: Table Prop
propLogicRules = Table "propLogic" $
  -- as in y == 0 || (y * c) / y == c once its second half is rewritten
  [ Rule "orNotAnd"  (POr (PAnd (PNeg p) q) p) [] (POr q p)
  , Rule "orAndNot"  (POr p (PAnd (PNeg p) q)) [] (POr p q)
  , Rule "leqOrZero" (POr (PLEq a k) (PEq (Lit 0) a)) [] (PLEq a k)
  , Rule "zeroOrLeq" (POr (PEq (Lit 0) a) (PLEq a k)) [] (PLEq a k)
  , Rule "leqOrGt"   (POr (PLEq a k) (PLEq l a)) [l .= k .+ Lit 1] (PBool True)
  , Rule "notTrue"   (PNeg (PBool True))   [] (PBool False)
  , Rule "notFalse"  (PNeg (PBool False))  [] (PBool True)
  , Rule "notNot"    (PNeg (PNeg p))       [] p
  , Rule "notGt"     (PNeg (PGT a b))      [] (PLEq a b)
  , Rule "notGeq"    (PNeg (PGEq a b))     [] (PLT a b)
  , Rule "notLt"     (PNeg (PLT a b))      [] (PLEq b a)
  , Rule "notLeq"    (PNeg (PLEq a b))     [] (PLT b a)
  , Rule "notAnd"    (PNeg (PAnd p q))     [] (POr (PNeg p) (PNeg q))
  , Rule "notOr"     (PNeg (POr p q))      [] (PAnd (PNeg p) (PNeg q))
  ] <>
  [ Rule ("notOne" <> n)  (PNeg (PEq (Lit 1) e)) [] (PEq (Lit 0) e) | (n, e) <- comparisons ] <>
  [ Rule ("notZero" <> n) (PNeg (PEq (Lit 0) e)) [] (PEq (Lit 1) e) | (n, e) <- comparisons ] <>
  [ Rule "falseAnd"   (PAnd (PBool False) p)  [] (PBool False)
  , Rule "andFalse"   (PAnd p (PBool False))  [] (PBool False)
  , Rule "trueAnd"    (PAnd (PBool True) p)   [] p
  , Rule "andTrue"    (PAnd p (PBool True))   [] p
  , Rule "trueOr"     (POr (PBool True) p)    [] (PBool True)
  , Rule "orTrue"     (POr p (PBool True))    [] (PBool True)
  , Rule "orFalse"    (POr p (PBool False))   [] p
  , Rule "falseOr"    (POr (PBool False) p)   [] p
  , Rule "andOrL"     (PAnd p (POr p q))      [] p
  , Rule "andOrR"     (PAnd p (POr q p))      [] p
  , Rule "orAndL"     (POr p (PAnd p q))      [] p
  , Rule "orAndR"     (POr p (PAnd q p))      [] p
  , Rule "implTrue"   (PImpl p (PBool True))  [] (PBool True)
  , Rule "trueImpl"   (PImpl (PBool True) p)  [] p
  , Rule "falseImpl"  (PImpl (PBool False) p) [] (PBool True)
  , Rule "implSelf"   (PImpl p p)             [] (PBool True)
  ]

p, q :: Prop
p = propVar "p"
q = propVar "q"

maxWord, minSigned, maxSigned :: Expr EWord
maxWord = Lit maxBound
minSigned = Lit (2 ^ (255 :: Int))
maxSigned = Lit (2 ^ (255 :: Int) - 1)

a, b, c, d, k, l, m :: Expr EWord
a = Var "a"; b = Var "b"; c = Var "c"; d = Var "d"
k = Var "k"; l = Var "l"; m = Var "m"

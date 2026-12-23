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
tables = [iszeroRules, iteRules, eqLitRules, eqRules, overflowRules, ltSelfRules, compareRules]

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

maxWord, minSigned, maxSigned :: Expr EWord
maxWord = Lit maxBound
minSigned = Lit (2 ^ (255 :: Int))
maxSigned = Lit (2 ^ (255 :: Int) - 1)

a, b, c, d, k, l :: Expr EWord
a = Var "a"; b = Var "b"; c = Var "c"; d = Var "d"
k = Var "k"; l = Var "l"

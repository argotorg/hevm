{- |
   Module: EVM.LeanExport
   Description: Lean statements of the facts hevm relies on, for the proofs in @lean/@.
-}
module EVM.LeanExport (tests) where

import Prelude hiding (LT, GT)

import Control.Monad (forM_)
import Data.ByteString.Char8 qualified as BS
import Data.Char (isAlphaNum, toLower)
import Data.Containers.ListUtils (nubOrd)
import Data.List (intercalate)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import System.Environment (lookupEnv)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.SMT.AbstractLemmas
import EVM.Rules
import EVM.Traversals (foldExpr)
import EVM.Types hiding ((.<=), (.<), word)

-- | The proofs are only about hevm if the statements are what it uses now.
tests :: TestTree
tests = testCase "lean-statements-current" $ do
  update <- lookupEnv "HEVM_UPDATE_LEAN"
  forM_ leanExports $ \(path, contents) -> do
    let new = encodeUtf8 (T.pack contents)
    case update of
      Just _ -> BS.writeFile path new
      Nothing -> do
        old <- BS.filter (/= '\r') <$> BS.readFile path
        assertBool (path <> " is out of date: run test/scripts/lean-export.sh") (old == new)

-- | The generated files, by path.
leanExports :: [(FilePath, String)]
leanExports = concatMap files
  [ Theory "AbstractLemmas" "`schema` in src/EVM/SMT/AbstractLemmas.hs" abstractLemmas
  , Theory "Rules" "`tables` in src/EVM/Rules.hs" rewriteRules
  ]
  where files t = [ ("lean/Hevm/" <> t.name <> "/Statements.lean", statements t)
                  , ("lean/Hevm/" <> t.name <> "/Proven.lean", proven t) ]

data Theory = Theory
  { name       :: String
  , source     :: String
  , statements :: [Statement]
  }

-- | All the premises together imply all the conclusions, for all words.
data Statement = Statement
  { name        :: String
  , vars        :: [Text]
  , premises    :: [Rel]
  , conclusions :: [Rel]
  }

abstractLemmas :: [Statement]
abstractLemmas =
  [ Statement (lemmaName family index (length s.clauses)) (s.lits <> s.vars) clause.premises clause.conclusions
  | family <- [minBound .. maxBound], let s = schema family
  , (index, clause) <- zip [1 :: Int ..] s.clauses ]
  where
    lemmaName family index count = decapitalize (show family) <> (if count == 1 then "" else show index)
    decapitalize = \case (c:cs) -> toLower c : cs; [] -> []

rewriteRules :: [Statement]
rewriteRules =
  [ Statement (table.name <> "_" <> rule.name) (nubOrd (foldExpr wordVar [] rule.lhs)) rule.side [rule.lhs .= rule.rhs]
  | table <- tables, rule <- table.rules ]
  where
    wordVar :: Expr a -> [Text]
    wordVar = \case Var v -> [v]; _ -> []

header :: Theory -> String
header t = "-- Generated from " <> t.source <> " by test/scripts/lean-export.sh. Do not edit."

statements :: Theory -> String
statements t = unlines $
  [ header t, "import Hevm.Word", "", "namespace Hevm." <> t.name <> ".Statements" ]
  <> concatMap statement t.statements
  <> [ "", "end Hevm." <> t.name <> ".Statements" ]
  where
    statement s =
      [ "", "def " <> s.name <> " : Prop := ∀ " <> unwords (T.unpack <$> s.vars) <> " : Word," ]
      <> [ "  " <> rel p <> " →" | p <- s.premises ]
      <> [ "  " <> intercalate " ∧ " (rel <$> s.conclusions) ]

-- | Fails to compile if a statement has no proof.
proven :: Theory -> String
proven t = unlines $
  [ header t, "import Hevm." <> t.name <> ".Proofs", "", "namespace Hevm." <> t.name, "", "theorem all_proven :" ]
  <> [ "    Statements." <> s.name <> (if i == length t.statements then " :=" else " ∧")
     | (i, s) <- zip [1 ..] t.statements ]
  <> [ "  ⟨" <> intercalate ",\n   " ((.name) <$> t.statements) <> "⟩", "", "end Hevm." <> t.name ]

rel :: Rel -> String
rel (Rel op a b) = word a <> sym <> word b
  where sym = case op of Le -> " ≤ "; Lt -> " < "; Eql -> " = "; Ne -> " ≠ "

word :: Expr EWord -> String
word = \case
  Lit w -> show (toInteger w)
  Var v | T.all isAlphaNum v -> T.unpack v
  Add a b -> app "add" [a, b]
  Sub a b -> app "sub" [a, b]
  Mul a b -> app "mul" [a, b]
  Div a b -> app "div" [a, b]
  Mod a b -> app "mod" [a, b]
  MulMod a b c -> app "mulmod" [a, b, c]
  LT a b -> app "lt" [a, b]
  GT a b -> app "gt" [a, b]
  LEq a b -> app "leq" [a, b]
  GEq a b -> app "geq" [a, b]
  SLT a b -> app "slt" [a, b]
  SGT a b -> app "sgt" [a, b]
  Eq a b -> app "eq" [a, b]
  IsZero a -> app "iszero" [a]
  And a b -> app "and" [a, b]
  Or a b -> app "or" [a, b]
  Xor a b -> app "xor" [a, b]
  Not a -> app "not" [a]
  ITE a b c -> app "ite" [a, b, c]
  e -> internalError $ "no Lean form for " <> show e
  where app fn args = "(" <> unwords (fn : fmap word args) <> ")"

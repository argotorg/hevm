{- |
   Module: EVM.LeanExport
   Description: Lean statements of the facts hevm relies on, for the proofs in @lean/@.
-}
module EVM.LeanExport (tests) where

import Control.Monad (forM_)
import Data.ByteString.Char8 qualified as BS
import Data.Char (isAlphaNum, toLower)
import Data.List (intercalate)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import System.Environment (lookupEnv)
import Test.Tasty
import Test.Tasty.HUnit

import EVM.SMT.AbstractLemmas
import EVM.Types hiding (Eq, word)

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
leanExports =
  [ ("lean/Hevm/AbstractLemmas/Statements.lean", statements)
  , ("lean/Hevm/AbstractLemmas/Proven.lean", proven)
  ]

data Statement = Statement
  { name   :: String
  , vars   :: [Text]
  , clause :: Clause
  }

abstractLemmas :: [Statement]
abstractLemmas =
  [ Statement (lemmaName family index (length s.clauses)) (s.lits <> s.vars) clause
  | family <- [minBound .. maxBound], let s = schema family
  , (index, clause) <- zip [1 :: Int ..] s.clauses ]
  where
    lemmaName family index count = decapitalize (show family) <> (if count == 1 then "" else show index)
    decapitalize = \case (c:cs) -> toLower c : cs; [] -> []

generated :: String
generated = "-- Generated from `schema` in src/EVM/SMT/AbstractLemmas.hs by test/scripts/lean-export.sh. Do not edit."

statements :: String
statements = unlines $
  [ generated, "import Hevm.Word", "", "namespace Hevm.AbstractLemmas.Statements" ]
  <> concatMap statement abstractLemmas
  <> [ "", "end Hevm.AbstractLemmas.Statements" ]
  where
    statement s =
      [ "", "def " <> s.name <> " : Prop := ∀ " <> unwords (T.unpack <$> s.vars) <> " : Word," ]
      <> [ "  " <> rel p <> " →" | p <- s.clause.premises ]
      <> [ "  " <> intercalate " ∧ " (rel <$> s.clause.conclusions) ]

-- | Fails to compile if a statement has no proof.
proven :: String
proven = unlines $
  [ generated, "import Hevm.AbstractLemmas.Proofs", "", "namespace Hevm.AbstractLemmas", ""
  , "theorem all_proven :" ]
  <> [ "    Statements." <> s.name <> (if i == length abstractLemmas then " :=" else " ∧")
     | (i, s) <- zip [1 ..] abstractLemmas ]
  <> [ "  ⟨" <> intercalate ",\n   " ((.name) <$> abstractLemmas) <> "⟩", "", "end Hevm.AbstractLemmas" ]

rel :: Rel -> String
rel (Rel op a b) = word a <> sym <> word b
  where sym = case op of Le -> " ≤ "; Lt -> " < "; Eq -> " = "; Ne -> " ≠ "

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
  e -> internalError $ "no Lean form for " <> show e
  where app fn args = "(" <> unwords (fn : fmap word args) <> ")"

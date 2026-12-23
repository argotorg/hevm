{-# LANGUAGE TemplateHaskell #-}

{- |
   Module: EVM.Rules.TH
   Description: Compiles a rule table into a pattern match

   The generated code refers to the smart constructors of "EVM.Expr", so it can
   only be spliced there.
-}
module EVM.Rules.TH (compileTable) where

import Prelude hiding (LT, GT)

import Control.Monad.State.Strict (StateT(..), runStateT, modify', gets, lift)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Language.Haskell.TH

import EVM.Rules
import EVM.Types

-- | @\\case lhs | side -> Just rhs; ...; _ -> Nothing@
compileTable :: Table -> Q Exp
compileTable t = lamCaseE (fmap rule t.rules <> [match wildP (normalB [| Nothing |]) []])

data Vars = Vars
  { bound  :: Map Text Name
  , equal  :: [(Name, Name)]   -- ^ occurrences of one variable
  }

rule :: Rule -> Q Match
rule r = do
  (p, vars) <- runStateT (pat r.lhs) (Vars mempty [])
  let same = [ [| $(varE x) == $(varE y) |] | (x, y) <- reverse vars.equal ]
      guards = same <> fmap (sideCond vars.bound) r.side
      result = [| Just $(build vars.bound r.rhs) |]
      body = if null guards then normalB result
             else guardedB [normalGE (foldr1 (\x y -> [| $x && $y |]) guards) result]
      used = varsOf r.rhs <> concat [ varsOf x <> varsOf y | Rel _ x y <- r.side ]
      unused = [ n | (v, n) <- Map.toList vars.bound, v `notElem` used, n `notElem` concat [[x, y] | (x, y) <- vars.equal] ]
  match (pure (blank unused p)) body []

-- | Variables nothing refers to, as wildcards, or GHC warns about them
blank :: [Name] -> Pat -> Pat
blank unused = go
  where
    go = \case
      VarP n | n `elem` unused -> WildP
      ConP n ts ps -> ConP n ts (go <$> ps)
      p -> p

pat :: Expr EWord -> StateT Vars Q Pat
pat = \case
  Var v -> do
    n <- lift (newName (T.unpack v))
    gets (Map.lookup v . (.bound)) >>= \case
      Nothing -> modify' (\s -> s { bound = Map.insert v n s.bound })
      Just first -> modify' (\s -> s { equal = (first, n) : s.equal })
    pure $ if isLitVar v then ConP 'Lit [] [VarP n] else VarP n
  Lit w -> pure $ ConP 'Lit [] [LitP (IntegerL (toInteger w))]
  e | Just (con, _, args) <- op e -> ConP con [] <$> mapM pat args
    | otherwise -> fail $ "no pattern for " <> show e

-- | A term built with the smart constructors, or a literal if it only has literals
build :: Map Text Name -> Expr EWord -> Q Exp
build vars e
  | all isLitVar (varsOf e) = [| Lit $(value vars e) |]
  | otherwise = case e of
      Var v -> varE (vars Map.! v)
      ITE x y z -> [| ITE $(build vars x) $(build vars y) $(build vars z) |]
      _ | Just (_, smart, args) <- op e -> foldl appE (varE (mkName ("EVM.Expr." <> smart))) (build vars <$> args)
        | otherwise -> fail $ "cannot build " <> show e

-- | The value of a term with only literals
value :: Map Text Name -> Expr EWord -> Q Exp
value vars = \case
  Var v -> varE (vars Map.! v)
  Lit w -> [| $(litE (integerL (toInteger w))) :: W256 |]
  e | Just (_, smart, args) <- op e -> foldl appE (varE (mkName ("EVM.Expr." <> smart))) (value vars <$> args)
    | otherwise -> fail $ "cannot evaluate " <> show e

sideCond :: Map Text Name -> Rel -> Q Exp
sideCond vars (Rel o x y) = [| $rel $(value vars x) $(value vars y) |]
  where rel = case o of Le -> [| (<=) |]; Lt -> [| (<) |]; Eql -> [| (==) |]; Ne -> [| (/=) |]

varsOf :: Expr EWord -> [Text]
varsOf = \case
  Var v -> [v]
  e -> maybe [] (\(_, _, args) -> concatMap varsOf args) (op e)

-- | An operation's constructor, its function in "EVM.Expr", and its operands
op :: Expr EWord -> Maybe (Name, String, [Expr EWord])
op = \case
  Add a b -> Just ('Add, "add", [a, b])
  Sub a b -> Just ('Sub, "sub", [a, b])
  Mul a b -> Just ('Mul, "mul", [a, b])
  Div a b -> Just ('Div, "div", [a, b])
  Mod a b -> Just ('Mod, "mod", [a, b])
  LT a b -> Just ('LT, "lt", [a, b])
  GT a b -> Just ('GT, "gt", [a, b])
  LEq a b -> Just ('LEq, "leq", [a, b])
  GEq a b -> Just ('GEq, "geq", [a, b])
  SLT a b -> Just ('SLT, "slt", [a, b])
  SGT a b -> Just ('SGT, "sgt", [a, b])
  Eq a b -> Just ('Eq, "eq", [a, b])
  IsZero a -> Just ('IsZero, "iszero", [a])
  And a b -> Just ('And, "and", [a, b])
  Or a b -> Just ('Or, "or", [a, b])
  Xor a b -> Just ('Xor, "xor", [a, b])
  Not a -> Just ('Not, "not", [a])
  ITE a b c -> Just ('ITE, "ite", [a, b, c])
  _ -> Nothing

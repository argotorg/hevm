{-# LANGUAGE TemplateHaskell #-}

{- |
   Module: EVM.Rules.TH
   Description: Compiles a rule table into a pattern match

   The generated code refers to the smart constructors of "EVM.Expr", so it can
   only be spliced there.
-}
module EVM.Rules.TH (compileTable, compilePropTable, compileTableWith, compilePropTableWith, compileAnalysis, compileFunction
  , compileIntervals, compileMeet, compileMoved, compileFacts, intervalBounds
  , boundsUsed, operator, connective, Term(..), termVars) where

import Prelude hiding (LT, GT)

import Control.Monad (forM)
import Control.Monad.State.Strict (StateT(..), runStateT, modify', gets, lift)
import Data.Containers.ListUtils (nubOrd)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, mapMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Typeable (gcast)
import Language.Haskell.TH

import EVM.Rules
import EVM.Types

-- | @\\case lhs | side -> Just rhs; ...; _ -> Nothing@
compileTable :: Table (Expr EWord) -> Q Exp
compileTable = compile W

compilePropTable :: Table Prop -> Q Exp
compilePropTable = compile P

-- | @\\high -> \\case ...@, with @high@ for the greatest value of a term
compileTableWith :: Table (Expr EWord) -> Q Exp
compileTableWith = compileWith W

compilePropTableWith :: Table Prop -> Q Exp
compilePropTableWith = compileWith P

data Term = W (Expr EWord) | P Prop

-- | @\\own -> \\case ...@, the bound of a term, where @own@ is the same analysis on
-- the operands
compileAnalysis :: Analysis -> Q Exp
compileAnalysis (Analysis bound t) = do
  own <- newName "own"
  let analysis b = if b == bound then varE own else analysisFunction b
      unbounded = case bound of Low -> [| 0 |]; _ -> [| maxBound |]
  lamE [varP own] $ lamCaseE $
    fmap (ruleWith mempty analysis (\vars -> value vars . (.rhs)) W) t.rules <> [match wildP (normalB unbounded) []]

-- | @\\m .. -> \\case ...@ over the parameters of the function
compileFunction :: FunctionTable -> Q Exp
compileFunction (FunctionTable _ params t) = do
  names <- mapM (newName . T.unpack) params
  let matches = ruleWith (Map.fromList (zip params names)) analysisFunction justBuild W <$> t.rules
  lamE (varP <$> names) $ lamCaseE $ matches <> [match wildP (normalB [| Nothing |]) []]

justBuild :: Map Text Name -> Rule (Expr EWord) -> Q Exp
justBuild vars r = [| Just $(build vars r.rhs) |]

functionName :: Function -> Q Exp
functionName = varE . mkName . ("EVM.Expr." <>) . \case
  Hidden -> "dropHidden"
  Field -> "packedField"

analysisFunction :: Bound -> Q Exp
analysisFunction = varE . mkName . ("EVM.Expr." <>) . \case
  Ones -> "possibleOnes"
  Low -> "lowerBound"
  High -> "highestValue"
  b -> internalError $ "no function for " <> show b

-- | @\\own -> \\case ...@, the interval of a term, where @own@ is the same for the
-- operands. 'Nothing' is the empty interval.
compileIntervals :: [IntervalRule (Expr EWord)] -> Q Exp
compileIntervals rs = do
  own <- newName "own"
  let ruleOf r = do
        (p, vars) <- intervalPattern W r
        let result names = guarded names r (intervalOf names r.interval)
        case [ v | (v, From) <- intervalBounds r ] of
          [] -> match (pure p) (guardedB [result vars]) []
          v : _ -> do
            found <- newName "found"
            (f, t) <- (,) <$> newName "_from" <*> newName "_to"
            let names = vars <> Map.fromList [(v <> "From", f), (v <> "To", t)]
                empty = (,) <$> patG [bindS [p| Nothing |] (varE found)] <*> [| Nothing |]
                some = (,) <$> patG [bindS (conP 'Just [tupP [varP f, varP t]]) (varE found), noBindS (allHold names r.side)]
                           <*> intervalOf names r.interval
            match (pure p) (guardedB [empty, some]) [valD (varP found) (normalB [| $(varE own) $(varE (vars Map.! v)) |]) []]
  lamE [varP own] $ lamCaseE $ fmap ruleOf rs <> [match wildP (normalB [| Just (0, maxBound) |]) []]

-- | @\\(from, to) low high -> ...@. The last rule must have no condition.
compileMeet :: [IntervalRule (Expr EWord)] -> Q Exp
compileMeet rs = do
  f <- newName "from"; t <- newName "to"; l <- newName "low"; h <- newName "high"
  let names = Map.fromList [("aFrom", f), ("aTo", t), ("aLow", l), ("aHigh", h)]
  lamE [tupP [varP f, varP t], varP l, varP h] $ multiIfE [ guarded names r (intervalOf names r.interval) | r <- rs ]

-- | @\\low high -> \\case ...@, the operand and its interval from the bounds of the term
compileMoved :: [IntervalRule (Expr EWord)] -> Q Exp
compileMoved rs = do
  l <- newName "low"; h <- newName "high"
  lamE [varP l, varP h] $ aboutOperand W (\_ _ -> Map.fromList [("tLow", varE l), ("tHigh", varE h)]) rs

-- | @\\high -> \\case ...@, the operand and its interval if the proposition holds, where
-- @high@ gives an upper bound of a term
compileFacts :: [IntervalRule Prop] -> Q Exp
compileFacts rs = do
  h <- newName "_high"
  lamE [varP h] $ aboutOperand P (\vars r -> Map.fromList
    [ (v <> "High", [| $(varE h) $(varE (vars Map.! v)) |]) | (v, High) <- intervalBounds r ]) rs

aboutOperand :: (t -> Term) -> (Map Text Name -> IntervalRule t -> Map Text (Q Exp)) -> [IntervalRule t] -> Q Exp
aboutOperand toTerm given rs = lamCaseE (fmap ruleOf rs <> [match wildP (normalB [| Nothing |]) []])
  where
    ruleOf r = do
      (p, vars) <- intervalPattern toTerm r
      bounds <- forM (Map.toList (given vars r)) $ \(v, e) -> (v, , e) <$> newName "_bound"
      let names = vars <> Map.fromList [ (v, n) | (v, n, _) <- bounds ]
          result = case r.interval of
            Empty -> fail "an empty interval of an operand"
            Interval x y -> [| Just ($(varE (vars Map.! "a")), ($(value names x), $(value names y))) |]
      match (pure p) (guardedB [guarded names r result]) [ valD (varP n) (normalB e) [] | (_, n, e) <- bounds ]

intervalPattern :: (t -> Term) -> IntervalRule t -> Q (Pat, Map Text Name)
intervalPattern toTerm r = do
  (p, vars) <- runStateT (patOf (toTerm r.lhs)) (Vars mempty [])
  let used = intervalVars r <> fmap fst (intervalBounds r) <> case toTerm r.lhs of P _ -> ["a"]; W _ -> []
      operand = [ "a" | (_, "t") <- [ (b, v) | (v, b) <- intervalBounds r ] ]
  pure (blank [ n | (v, n) <- Map.toList vars.bound, v `notElem` used <> operand ] p, vars.bound)

guarded :: Map Text Name -> IntervalRule t -> Q Exp -> Q (Guard, Exp)
guarded names r result = (,) <$> normalG (allHold names r.side) <*> result

allHold :: Map Text Name -> [Rel] -> Q Exp
allHold names = \case
  [] -> [| otherwise |]
  side -> foldr1 (\x y -> [| $x && $y |]) (sideCond names <$> side)

intervalOf :: Map Text Name -> Interval -> Q Exp
intervalOf names = \case
  Empty -> [| Nothing |]
  Interval x y -> [| Just ($(value names x), $(value names y)) |]

intervalVars :: IntervalRule t -> [Text]
intervalVars r = concat [ varsOf x <> varsOf y | Rel _ x y <- r.side ] <> case r.interval of
  Empty -> []
  Interval x y -> varsOf x <> varsOf y

-- | The variables whose bounds a rule refers to. An interval has both its ends.
intervalBounds :: IntervalRule t -> [(Text, Bound)]
intervalBounds r = nubOrd (concat [ if b `elem` [From, To] then [(v, From), (v, To)] else [(v, b)] | (v, b) <- mapMaybe boundOf (intervalVars r) ])


compile :: (t -> Term) -> Table t -> Q Exp
compile toTerm = tableCases analysisFunction toTerm

compileWith :: (t -> Term) -> Table t -> Q Exp
compileWith toTerm t = do
  h <- newName "high"
  lamE [varP h] $ tableCases (\case High -> varE h; b -> analysisFunction b) toTerm t

tableCases :: (Bound -> Q Exp) -> (t -> Term) -> Table t -> Q Exp
tableCases analysis toTerm t = lamCaseE (fmap ruleOf t.rules <> [match wildP (normalB [| Nothing |]) []])
  where ruleOf = ruleWith mempty analysis (\vars r -> [| Just $(buildOf vars (toTerm r.rhs)) |]) toTerm

data Vars = Vars
  { bound  :: Map Text Name
  , equal  :: [(Name, Name)]   -- ^ occurrences of one variable
  }

ruleWith :: Map Text Name -> (Bound -> Q Exp) -> (Map Text Name -> Rule t -> Q Exp) -> (t -> Term) -> Rule t -> Q Match
ruleWith params analysis result toTerm r = do
  (p, vars) <- runStateT (patOf (toTerm r.lhs)) (Vars params [])
  bounds <- forM (boundsUsed toTerm r) $ \(v, b) -> do
    n <- newName "bound"
    pure (v <> T.pack (show b), n, valD (varP n) (normalB [| $(analysis b) $(varE (vars.bound Map.! v)) |]) [])
  chosen <- forM (choiceOf r) $ \c -> do
    n <- newName "chosen"
    pure (n, valD (varP n) (normalB (choose vars.bound c)) [])
  let withBounds = Map.fromList [ ("m", n) | Just (n, _) <- [chosen] ] <> vars.bound <> Map.fromList [ (v, n) | (v, n, _) <- bounds ]
  (called, names) <- maybe (pure ([], withBounds)) (callGuards withBounds) (callsOf r)
  let same = [ [| $(varE x) == $(varE y) |] | (x, y) <- reverse vars.equal ]
      conditions = same <> fmap (sideCond names) r.side
      guards = [ noBindS (foldr1 (\x y -> [| $x && $y |]) conditions) | not (null conditions) ] <> called
      body = if null guards then normalB (result names r)
             else guardedB [ (,) <$> patG guards <*> result names r ]
      callVars = concat [ v : concatMap varsOf ps | Just (Calls _ cs) <- [callsOf r], Call _ ps (Var v) <- cs ]
      used = termVars (toTerm r.rhs) <> concat [ varsOf x <> varsOf y | Rel _ x y <- r.side ]
             <> fmap fst (boundsUsed toTerm r) <> callVars
      unused = [ n | (v, n) <- Map.toList vars.bound, v `notElem` used, n `notElem` concat [[x, y] | (x, y) <- vars.equal] ]
  match (pure (blank unused p)) body ([ dec | (_, _, dec) <- bounds ] <> [ dec | Just (_, dec) <- [chosen] ])

choose :: Map Text Name -> Choice -> Q Exp
choose vars = \case
  Gcd x y -> [| Prelude.gcd $(value vars x) $(value vars y) |]
  OddInverse x -> [| $(varE (mkName "EVM.Expr.oddInverse")) $(value vars x) |]

-- | Guards that make the calls, and the names of their results
callGuards :: Map Text Name -> Calls -> Q ([Q Stmt], Map Text Name)
callGuards vars (Calls need calls) = do
  made <- forM calls $ \(Call f ps operand) -> do
    let v = T.concat (varsOf operand)
    result <- newName "new"
    returned <- newName "returned"
    pure (v, result, returned, foldl appE (functionName f) (fmap (value vars) ps <> [varE (vars Map.! v)]))
  let returns = [ letS [valD (varP returned) (normalB call) []] | (_, _, returned, call) <- made ]
      orSame = [ letS [valD (varP result) (normalB [| fromMaybe $(varE (vars Map.! v)) $(varE returned) |]) []]
               | (v, result, returned, _) <- made ]
      stmts = case need of
        All -> [ bindS (conP 'Just [varP result]) call | (_, result, _, call) <- made ]
        Any -> returns <> [noBindS [| any isJust $(listE [ varE returned | (_, _, returned, _) <- made ]) |]] <> orSame
        None -> returns <> orSame
  pure (stmts, vars <> Map.fromList [ (v <> "New", result) | (v, result, _, _) <- made ])

-- | The variables whose bounds a rule refers to
boundsUsed :: (t -> Term) -> Rule t -> [(Text, Bound)]
boundsUsed toTerm r = nubOrd (mapMaybe boundOf (concat [ varsOf x <> varsOf y | Rel _ x y <- r.side ] <> termVars (toTerm r.rhs)))

-- | Variables nothing refers to, as wildcards, or GHC warns about them
blank :: [Name] -> Pat -> Pat
blank unused = go
  where
    go = \case
      VarP n | n `elem` unused -> WildP
      ConP n ts ps -> ConP n ts (go <$> ps)
      p -> p

patOf :: Term -> StateT Vars Q Pat
patOf = \case
  W e -> pat e
  P e | Just v <- propVarName e -> VarP <$> occurrence v
  P (PBool b) -> pure $ ConP 'PBool [] [ConP (if b then 'True else 'False) [] []]
  P e | Just (con, _, args) <- connective e -> ConP con [] <$> mapM patOf args
      | otherwise -> fail $ "no pattern for " <> show e

occurrence :: Text -> StateT Vars Q Name
occurrence v = do
  n <- lift (newName (T.unpack v))
  gets (Map.lookup v . (.bound)) >>= \case
    Nothing -> modify' (\s -> s { bound = Map.insert v n s.bound })
    Just first -> modify' (\s -> s { equal = (first, n) : s.equal })
  pure n

pat :: Expr EWord -> StateT Vars Q Pat
pat = \case
  Var v -> do
    n <- occurrence v
    pure $ if isLitVar v then ConP 'Lit [] [VarP n] else VarP n
  Lit w -> pure $ ConP 'Lit [] [LitP (IntegerL (toInteger w))]
  e | Just (con, _, args) <- operator e -> ConP con [] <$> mapM pat args
    | otherwise -> fail $ "no pattern for " <> show e

buildOf :: Map Text Name -> Term -> Q Exp
buildOf vars = \case
  W e -> build vars e
  P e | Just v <- propVarName e -> varE (vars Map.! v)
  P (PBool b) -> [| PBool b |]
  P e | Just (con, _, args) <- connective e ->
          foldl appE (if con == 'PEq then varE (mkName "EVM.Expr.peq") else conE con) (buildOf vars <$> args)
      | otherwise -> fail $ "cannot build " <> show e

-- | A term built with the smart constructors, or a literal if it only has literals
build :: Map Text Name -> Expr EWord -> Q Exp
build vars e
  | all isLitVar (varsOf e) = [| Lit $(value vars e) |]
  | otherwise = case e of
      Var v -> varE (vars Map.! v)
      ITE x y z -> [| ITE $(build vars x) $(build vars y) $(build vars z) |]
      _ | Just (_, smart, args) <- operator e -> foldl appE (varE (mkName ("EVM.Expr." <> smart))) (build vars <$> args)
        | otherwise -> fail $ "cannot build " <> show e

-- | The value of a term with only literals
value :: Map Text Name -> Expr EWord -> Q Exp
value vars = \case
  Var v -> varE (vars Map.! v)
  Lit w -> [| $(litE (integerL (toInteger w))) :: W256 |]
  Min x y -> [| Prelude.min $(value vars x) $(value vars y) |]
  Max x y -> [| Prelude.max $(value vars x) $(value vars y) |]
  e | Just (_, smart, args) <- operator e -> foldl appE (varE (mkName ("EVM.Expr." <> smart))) (value vars <$> args)
    | otherwise -> fail $ "cannot evaluate " <> show e

sideCond :: Map Text Name -> Rel -> Q Exp
sideCond vars (Rel o x y) = [| $rel $(value vars x) $(value vars y) |]
  where rel = case o of Le -> [| (<=) |]; Lt -> [| (<) |]; Eql -> [| (==) |]; Ne -> [| (/=) |]

varsOf :: Expr EWord -> [Text]
varsOf = \case
  Var v -> [v]
  e -> maybe [] (\(_, _, args) -> concatMap varsOf args) (operator e)

termVars :: Term -> [Text]
termVars = \case
  W e -> varsOf e
  P e | Just v <- propVarName e -> [v]
      | otherwise -> maybe [] (\(_, _, args) -> concatMap termVars args) (connective e)

-- | A proposition's constructor, its Lean symbol, and its operands
connective :: Prop -> Maybe (Name, String, [Term])
connective = \case
  PEq x y | Just x' <- gcast x, Just y' <- gcast y -> Just ('PEq, "=", [W x', W y'])
  PLT x y -> Just ('PLT, "<", [W x, W y])
  PGT x y -> Just ('PGT, ">", [W x, W y])
  PLEq x y -> Just ('PLEq, "≤", [W x, W y])
  PGEq x y -> Just ('PGEq, "≥", [W x, W y])
  PNeg x -> Just ('PNeg, "¬", [P x])
  PAnd x y -> Just ('PAnd, "∧", [P x, P y])
  POr x y -> Just ('POr, "∨", [P x, P y])
  PImpl x y -> Just ('PImpl, "→", [P x, P y])
  _ -> Nothing

-- | An operation's constructor, its function in "EVM.Expr", and its operands
operator :: Expr EWord -> Maybe (Name, String, [Expr EWord])
operator = \case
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
  CLZ a -> Just ('CLZ, "clz", [a])
  SEx a b -> Just ('SEx, "sex", [a, b])
  SDiv a b -> Just ('SDiv, "sdiv", [a, b])
  SMod a b -> Just ('SMod, "smod", [a, b])
  AddMod a b c -> Just ('AddMod, "addmod", [a, b, c])
  MulMod a b c -> Just ('MulMod, "mulmod", [a, b, c])
  Exp a b -> Just ('Exp, "exp", [a, b])
  SHL a b -> Just ('SHL, "shl", [a, b])
  SHR a b -> Just ('SHR, "shr", [a, b])
  SAR a b -> Just ('SAR, "sar", [a, b])
  Min a b -> Just ('Min, "min", [a, b])
  Max a b -> Just ('Max, "max", [a, b])
  ITE a b c -> Just ('ITE, "ite", [a, b, c])
  _ -> Nothing

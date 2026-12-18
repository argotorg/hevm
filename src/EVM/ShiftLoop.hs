-- | Conservative summaries for bounded, stack-only loops.
module EVM.ShiftLoop (ShiftLoop(..), shiftLoop, bounds) where

import Control.Monad (guard)
import Control.Monad.Trans.Writer.Strict (WriterT, execWriterT, runWriterT, tell)
import Data.Bits ((.&.), countLeadingZeros, shiftL, shiftR)
import Data.ByteString qualified as BS
import Data.List (nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Semigroup (Max(..))

import EVM.Expr qualified as Expr
import EVM.Op (getOp)
import EVM.Types (EType(EWord), Expr(Lit), GenericOp(..), Prop(..), W256, fromBE, pand, por)

data Step = Plain (GenericOp Integer) | Skip [Step] | Revert
  deriving (Eq, Show)

data ShiftLoop = ShiftLoop
  { exitPC :: Int
  , counterSlot :: Int  -- ^ One-based depth on entry
  , written :: Int      -- ^ Deepest stack slot the body may change
  , mayRevert :: Bool
  , shiftBits :: Int
  , body :: [Step]
  } deriving (Eq, Show)

-- | Recognize while (n != 0) { ...; n >>= k; }. Every back edge shifts
-- the same untouched counter, so even a full word needs at most 256 trips.
shiftLoop :: BS.ByteString -> (Int -> Bool) -> Int -> Int -> Maybe ShiftLoop
shiftLoop code isDest pc height = do
  [0x5b, 0x5f, dup, 0x14, 0x61, h, l, 0x57] <- bytes pc 8
  let slot = fromIntegral dup - 0x80
      exit = addr h l
  guard (slot >= 1 && slot <= 15 && slot <= height && height + 2 <= 1024)
  guard (exit >= pc + 19 && isDest pc && isDest exit)
  [0x60, k, d, 0x90, 0x1c, swap, 0x50, 0x61, a, b, 0x56] <- bytes (exit - 11) 11
  guard (k > 0 && d == dup && swap == dup + 0x0f && addr a b == pc)
  (w, r, body) <- scan (pc + 8) (exit - 11) 0 0 False
  guard (w < slot)
  pure (ShiftLoop exit slot w r (fromIntegral k) body)
  where
    addr h l = 256 * fromIntegral h + fromIntegral l
    bytes i n = BS.unpack (BS.take n (BS.drop i code)) <$ guard (i >= 0 && i + n <= BS.length code)

    -- Each forward skip must enclose a balanced block. Only SWAP can
    -- touch the entry stack. All other operands must be temporaries.
    scan i end depth w r
      | i > end || height + depth > 1024 = Nothing
      | i == end = (w, r, []) <$ guard (depth == 0)
      | otherwise = case op of
          OpPush 2 | i + 3 < end, BS.index code (i + 3) == 0x57 -> do
            let target = addr (BS.index code (i + 1)) (BS.index code (i + 2))
            guard (depth == 1 && i + 4 <= target && target < end && isDest target)
            (w', r', block) <- if target == i + 7 && bytes (i + 4) 3 == Just [0x5f, 0x5f, 0xfd]
              then Just (w, True, [Revert])
              else scan (i + 4) target 0 w r
            prepend (Skip block) <$> scan (target + 1) end 0 w' r'
          OpPush n ->
            let value = fromBE (BS.take (fromIntegral n) (BS.drop (i + 1) code))
            in prepend (Plain (OpPush value)) <$> scan (i + 1 + fromIntegral n) end (depth + 1) w r
          OpPush0 -> step (depth + 1)
          OpDup n | fromIntegral n <= height + depth -> step (depth + 1)
          OpSwap n | depth >= 1 && fromIntegral n < height + depth ->
            prepend instr <$> scan (i + 1) end depth (max w (fromIntegral n + 1 - depth)) r
          OpPop | depth >= 1 -> step (depth - 1)
          OpIszero | depth >= 1 -> step depth
          _ | depth >= 2 && op `elem` [OpAdd, OpMul, OpSub, OpLt, OpGt, OpEq, OpAnd, OpShl, OpShr] ->
            step (depth - 1)
          _ -> Nothing
      where
        op = getOp (BS.index code i)
        instr = Plain (fromIntegral <$> op)
        step d = prepend instr <$> scan (i + 1) end d w r
        prepend s (u, v, ss) = (u, v, s:ss)

-- Unsigned intervals use unbounded integers. Any possible wrap loses the bound.
data Range = R !Integer !Integer deriving (Eq, Show)
type Stack = [Range]

largest :: Integer
largest = toInteger (maxBound :: W256)

unknown :: Range
unknown = R 0 largest

binary :: GenericOp Integer -> Range -> Range -> Range
binary op (R a b) (R c d) = case op of
  OpAnd | a == b && c == d -> R (a .&. c) (a .&. c)
  OpEq | a == b && c == d -> if a == c then R 1 1 else R 0 0
  OpMul | b * d <= largest -> R (a * c) (b * d)
  OpAdd | b + d <= largest -> R (a + c) (b + d)
  OpSub | a >= d -> R (a - d) (b - c)
  OpShr -> R (c `shiftR` bits b) (d `shiftR` bits a)
  OpShl | b < 256, d `shiftL` bits b <= largest -> R (c `shiftL` bits a) (d `shiftL` bits b)
  _ -> unknown
  where bits = fromInteger . min 256

-- Interpret every branch of a recognized body. Refine a duplicated slot
-- when the branch compares it to a constant. Other conditions can go either way.
-- Record the largest constant right shift to select one split point.
transfer :: [Step] -> Stack -> WriterT (Max Int) Maybe [Stack]
transfer [] xs = pure [xs]
transfer (Revert:_) _ = pure []
transfer (Plain (OpPush c):Plain (OpDup n):Plain cmp:rest) xs
  | n >= 2, cmp == OpLt || cmp == OpGt
  , Just (invert, block, after) <- conditional rest = do
    (front, R l h : back) <- pure (splitAt (fromIntegral n - 2) xs)
    let cut = if cmp == OpLt then c else c + 1
        slice a b = [front <> [R a b] <> back | a <= b]
        lower = slice l (min h (cut - 1))
        upper = slice (max l cut) h
        (skip, fall) = if (cmp == OpLt) /= invert then (lower, upper) else (upper, lower)
    done <- concat <$> traverse (transfer block) fall
    concat <$> traverse (transfer after) (skip <> done)
  where
    conditional (Plain OpIszero : Skip block : after) = Just (True, block, after)
    conditional (Skip block : after) = Just (False, block, after)
    conditional _ = Nothing
transfer (Skip block : after) (R l h:xs) = do
  done <- if l == 0 then transfer block xs else pure []
  concat <$> traverse (transfer after) ([xs | h > 0] <> done)
transfer (Plain op:rest) xs = do
  stack <- case (op, xs) of
    (OpPush c, _) -> pure (R c c : xs)
    (OpPush0, _) -> pure (R 0 0 : xs)
    (OpDup n, _) | x:_ <- drop (fromIntegral n - 1) xs -> pure (x:xs)
    (OpSwap n, x:ys) | (front, y:back) <- splitAt (fromIntegral n - 1) ys -> pure (y : front <> [x] <> back)
    (OpPop, _:ys) -> pure ys
    (OpIszero, _:ys) -> pure (unknown:ys)
    (_, a:b:ys) | op `elem` [OpAdd, OpMul, OpSub, OpLt, OpGt, OpEq, OpAnd, OpShl, OpShr] -> do
        case a of
          R n m | op == OpShr && n == m && n < 256 -> tell (Max (fromInteger n))
          _ -> pure ()
        pure (binary op a b:ys)
    _ -> fail "invalid loop stack"
  transfer rest stack
transfer _ _ = fail "invalid loop stack"

stepBody :: ShiftLoop -> Stack -> Maybe [Stack]
stepBody loop = fmap fst . runWriterT . transfer loop.body

-- Keep track of which initially zero slots have become positive. This
-- preserves bounds conditional on a counter or flag still being zero.
reachable :: ShiftLoop -> Int -> Stack -> Maybe [Stack]
reachable loop minimumTrips initial = go 0 [initial]
  where
    go n states | n > 255 `div` loop.shiftBits = Just states
    go n states = do
      outputs <- concat <$> traverse (stepBody loop) states
      let -- The counter is shifted outside the body. Forget it on every back edge.
          forget s = take loop.written s <> replicate (length s - loop.written) unknown
          earlier = if n < minimumTrips then [] else states
          key xs = [l == 0 | (R 0 0, R l _) <- zip (take loop.written initial) xs]
          join (R a b) (R c d) = R (min a c) (max b d)
          combined = Map.elems $ Map.fromListWith (zipWith join)
            [(key s, s) | s <- earlier <> map forget outputs]
      if combined == states then Just states else go (n + 1) combined

-- If n >= 2^m, at least floor(m/k) shifts precede the final nonzero digit.
lastTrip :: ShiftLoop -> W256 -> Stack -> Maybe [Stack]
lastTrip loop lo initial = do
  prior <- reachable loop ((255 - countLeadingZeros lo) `div` loop.shiftBits) initial
  let final s digit = take (loop.counterSlot - 1) s <> [R digit digit] <> drop loop.counterSlot s
  concat <$> traverse (stepBody loop)
    [final s d | s <- prior, d <- [1 .. 2 ^ loop.shiftBits - 1]]

-- Analyze the whole input range, then split one writable slot at a time
-- at the point where a right shift first yields a nonzero result.
bounds :: ShiftLoop -> [Prop] -> [Expr EWord] -> [Expr EWord] -> [Prop]
bounds loop assumptions before after
  | loop.written == 0 || loop.written > 4 || branches loop.body > 4 = []
  | otherwise = mapMaybe infer ((PBool True, initial) : splits)
  where
    changed = take loop.written before
    branches :: [Step] -> Int
    branches = sum . map (\case Skip block -> 1 + branches block; _ -> 0)
    entry (Lit n) = R (toInteger n) (toInteger n)
    entry x = R 0 (toInteger (Expr.possibleOnes x))
    initial = map entry changed <> replicate (16 - loop.written) unknown
    shift = execWriterT (transfer loop.body initial)
    splits =
      [ (inside x r, take i initial <> [r] <> drop (i + 1) initial)
      | (i, x) <- zip [0..] changed, R l h <- [entry x], l < h
      , Just (Max n) <- [shift], n > 0, let p = 2 ^ n, p <= h
      , r <- [R 0 ((p - 1) .&. h), R p p, R p (min (2 * p - 1) h)] ]
    (guardCounter, analyze)
      | loop.shiftBits <= 4, c:_ <- drop (loop.counterSlot - 1) before
      , Just (Expr.Bounds lo _ _) <- Map.lookup c (Expr.propBounds assumptions), lo > 0
      = (PLEq (Lit lo) c, lastTrip loop lo)
      | otherwise = (PBool True, reachable loop 0)
    infer (condition, stack) = do
      states <- analyze stack
      guard (not (null states))
      let results = nub (map (take loop.written) states)
      pure $ PImpl (PAnd guardCounter condition) (por [pand (zipWith inside after s) | s <- results])
    inside x (R a b)
      | a == b = PEq x (Lit (fromInteger a))
      | otherwise = pand $ [PLEq (Lit (fromInteger a)) x | a > 0] <> [PLEq x (Lit (fromInteger b)) | b < largest]

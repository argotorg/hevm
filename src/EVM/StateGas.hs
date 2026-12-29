-- | EIP-8037. A frame's execution gas is still the GAS opcode's
-- balance. The reservoir and its claims are separate from that balance
-- and from the ordinary end-of-transaction refund counter.
module EVM.StateGas
  ( Meter(left, spill), open, charge, credit, commit, restore, child, merge
  , perByte, newAccountCost, storageCost, delegationCost
  , Settlement(..), settle
  ) where

import Data.Word (Word64)

perByte, newAccountCost, storageCost, delegationCost :: Word64
perByte = 1530
newAccountCost = 120 * perByte
storageCost = 64 * perByte
delegationCost = 23 * perByte

data Meter = Meter
  { grant :: !Word64
  , left :: !Word64
  , baseline :: !Word64
  , spill :: !Word64
  , committed :: !Word64
  } deriving (Eq, Show)

open :: Word64 -> Meter
open n = Meter n n n 0 0

-- | Spend the reservoir first. The caller must afford any spill from
-- execution gas. Comparing the difference avoids adding two gas limits.
charge :: Word64 -> Word64 -> Meter -> Maybe (Word64, Meter)
charge amount gas m
  | amount <= m.left = Just (gas, m{left = m.left - amount})
  | extra > gas = Nothing
  | otherwise = Just (gas - extra, m{left = 0, spill = m.spill + extra})
  where extra = amount - m.left

-- | Return the amount to add to execution gas and the new meter.
-- Credits undo spill first, then refill the reservoir. A child may
-- release a slot paid for in an ancestor, exceeding its own grant.
credit :: Word64 -> Meter -> (Word64, Meter)
credit amount m =
  let paid = min amount m.spill
  in (paid, m{left = m.left + (amount - paid), spill = m.spill - paid})

-- | Authorizations survive failure of the dispatched message. Failure
-- before dispatch instead discards the entire preparation snapshot.
commit :: Meter -> Meter
commit m = m{baseline = m.left, committed = m.committed + m.spill, spill = 0}

-- | On REVERT return the spill to execution gas. An exceptional halt
-- restores the same reservoir but forfeits all remaining execution gas.
restore :: Meter -> (Word64, Meter)
restore m = (m.spill, m{left = m.baseline, spill = 0})

-- | The suspended parent's meter is a snapshot. The entire remaining
-- reservoir is available in the child, with no 63/64 restriction.
child :: Meter -> Meter
child = open . (.left)

-- | On success replace (do not add to) the suspended reservoir.
-- A refund in a different frame can now repay outstanding spill.
-- On failure the caller simply keeps its snapshot.
merge :: Meter -> Meter -> (Word64, Meter)
merge parent sub =
  let owed = parent.spill + sub.spill
      paid = min sub.left owed
  in (paid, parent{left = sub.left - paid, spill = owed - paid})

data Settlement = Settlement
  { userGas :: !Word64       -- ^ Fees and cumulative receipt gas
  , executionGas :: !Word64  -- ^ Pre-refund block execution contribution
  , stateGas :: !Word64      -- ^ Net state creation, clamped at zero
  } deriving (Eq, Show)

-- | EIPs 7778 and 8037. Apply the floor to the sender after the refund,
-- and independently to execution gas before refunds for block capacity.
settle :: Word64 -> Word64 -> Word64 -> Word64 -> Meter -> Settlement
settle limit calldataFloor refunds gas m =
  let gross = limit - gas - m.left
      state = max 0 (toInteger m.grant - toInteger m.left
                   + toInteger m.spill + toInteger m.committed)
      stateGas = fromInteger state
      executionGas = max calldataFloor (gross - stateGas)
      userGas = max calldataFloor (gross - min (gross `quot` 5) refunds)
  in Settlement{..}

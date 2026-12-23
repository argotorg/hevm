/-! EVM word operations over `BitVec 256`, as `src/EVM/Expr.hs` defines them on literals.
`Hevm.Spec` proves that each one agrees with the EVM specification. -/

namespace Hevm

abbrev Word := BitVec 256

def bool (b : Bool) : Word := if b then 1 else 0

def add (a b : Word) : Word := a + b
def sub (a b : Word) : Word := a - b
def mul (a b : Word) : Word := a * b
def div (a b : Word) : Word := if b = 0 then 0 else a / b
def mod (a b : Word) : Word := if b = 0 then 0 else a % b
def sdiv (a b : Word) : Word := if b = 0 then 0 else a.sdiv b
def smod (a b : Word) : Word := if b = 0 then 0 else a.srem b
def addmod (a b n : Word) : Word :=
  if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)
def mulmod (a b n : Word) : Word :=
  if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)
def exp (a b : Word) : Word := BitVec.ofNat 256 (a.toNat ^ b.toNat)

def lt (a b : Word) : Word := bool (a.ult b)
def gt (a b : Word) : Word := bool (b.ult a)
def leq (a b : Word) : Word := bool (a.ule b)
def geq (a b : Word) : Word := bool (b.ule a)
def slt (a b : Word) : Word := bool (a.slt b)
def sgt (a b : Word) : Word := bool (b.slt a)
def eq (a b : Word) : Word := bool (a == b)
def iszero (a : Word) : Word := bool (a == 0)

def and (a b : Word) : Word := a &&& b
def or (a b : Word) : Word := a ||| b
def xor (a b : Word) : Word := a ^^^ b
def not (a : Word) : Word := ~~~a

/-- The shift amount is the first operand, as in hevm. -/
def shl (s a : Word) : Word := if 256 ≤ s.toNat then 0 else a <<< s.toNat
def shr (s a : Word) : Word := if 256 ≤ s.toNat then 0 else a >>> s.toNat
def sar (s a : Word) : Word :=
  if 255 ≤ s.toNat then (if a.msb then BitVec.allOnes 256 else 0) else a.sshiftRight s.toNat

def clz (a : Word) : Word := a.clz
def sex (b x : Word) : Word :=
  if 32 ≤ b.toNat then x else
    let low := BitVec.allOnes 256 >>> (256 - (b.toNat * 8 + 7))
    if x.getLsbD (b.toNat * 8 + 7) then x ||| ~~~low else x &&& low

def umin (a b : Word) : Word := if a ≤ b then a else b
def umax (a b : Word) : Word := if a ≤ b then b else a

/-- `ITE` takes the first branch for any nonzero condition. -/
def ite (c t f : Word) : Word := if c = 0 then f else t

/-- `a` has no bit outside `m`. -/
def Ones (a m : Word) : Prop := a &&& m = a
def Low (a l : Word) : Prop := l ≤ a
def High (a h : Word) : Prop := a ≤ h
/-- `x` is in `[a, b]`, which wraps past `2 ^ 256` if `b < a`. -/
def Within (x a b : Word) : Prop := if a ≤ b then a ≤ x ∧ x ≤ b else a ≤ x ∨ x ≤ b

end Hevm

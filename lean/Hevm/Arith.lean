import Hevm.Word

/-! Word operations as operations on natural numbers, where they do not wrap. -/

namespace Hevm

theorem toNat_div (a b : Word) : (div a b).toNat = a.toNat / b.toNat := by
  unfold div; split
  · next h => subst h; simp
  · exact BitVec.toNat_udiv

theorem toNat_mod {a b : Word} (h : b ≠ 0) : (mod a b).toNat = a.toNat % b.toNat := by
  unfold mod; rw [if_neg h, BitVec.toNat_umod]

theorem mod_zero (a : Word) : mod a 0 = 0 := if_pos rfl

theorem toNat_mul {a b : Word} (h : a.toNat * b.toNat < 2 ^ 256) :
    (mul a b).toNat = a.toNat * b.toNat := by
  rw [mul, BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem toNat_add {a b : Word} (h : a.toNat + b.toNat < 2 ^ 256) :
    (add a b).toNat = a.toNat + b.toNat := by
  rw [add, BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem toNat_sub {a b : Word} (h : b ≤ a) : (sub a b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le h

theorem toNat_mulmod {a b n : Word} (h : n ≠ 0) :
    (mulmod a b n).toNat = a.toNat * b.toNat % n.toNat := by
  unfold mulmod
  rw [if_neg h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero fun k => h (BitVec.eq_of_toNat_eq k))) n.isLt

theorem pos_of_ne_zero {a : Word} (h : a ≠ 0) : 0 < a.toNat :=
  Nat.pos_of_ne_zero fun k => h (BitVec.eq_of_toNat_eq k)

theorem mul_comm (a b : Word) : mul a b = mul b a := BitVec.mul_comm a b

theorem mulmod_comm (a b n : Word) : mulmod a b n = mulmod b a n := by
  unfold mulmod; rw [Nat.mul_comm]

def max : Word := 115792089237316195423570985008687907853269984665640564039457584007913129639935

def uint128 : Word := 340282366920938463463374607431768211455

theorem toNat_max : max.toNat = 2 ^ 256 - 1 := rfl

theorem fits_uint128 {a b : Word} (ha : a ≤ uint128) (hb : b ≤ uint128) :
    a.toNat * b.toNat ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) :=
  Nat.mul_le_mul ha hb

theorem fits {a b : Word} (ha : a ≤ uint128) (hb : b ≤ uint128) :
    a.toNat * b.toNat < 2 ^ 256 :=
  Nat.lt_of_le_of_lt (fits_uint128 ha hb) (by decide)

theorem fits_max_div {c x : Word} (h : x ≤ div max c) : c.toNat * x.toNat ≤ 2 ^ 256 - 1 := by
  have h : x.toNat ≤ (div max c).toNat := h
  rw [toNat_div, toNat_max] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le _ _)

/-- The converse of `fits_max_div`, for a nonzero constant. -/
theorem le_max_div {c x : Word} (hc : c ≠ 0) (h : c.toNat * x.toNat < 2 ^ 256) :
    x ≤ div max c := by
  show x.toNat ≤ (div max c).toNat
  rw [toNat_div, toNat_max, Nat.le_div_iff_mul_le (pos_of_ne_zero hc), Nat.mul_comm]
  omega

/-- A divisor is stated as `mod a b = 0`, which also holds for `b = 0`. -/
theorem dvd_or_zero {a b : Word} (h : mod a b = 0) : b = 0 ∨ b.toNat ∣ a.toNat := by
  by_cases z : b = 0
  · exact .inl z
  · refine .inr (Nat.dvd_of_mod_eq_zero ?_)
    rw [← toNat_mod z, h]; rfl

end Hevm

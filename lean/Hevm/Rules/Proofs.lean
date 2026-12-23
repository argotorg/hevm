import Hevm.Arith
import Hevm.Rules.Statements

namespace Hevm.Rules

theorem bool_congr {p q : Bool} (h : p = true ↔ q = true) : bool p = bool q := by
  cases p <;> cases q <;> simp_all

@[simp] theorem bool_eq_zero {p : Bool} : bool p = 0 ↔ p = false := by
  cases p <;> simp [bool]

theorem iszero_zero : iszero 0 = 1 := rfl
theorem iszero_of_ne {a : Word} (h : a ≠ 0) : iszero a = 0 := by
  rw [iszero, bool_eq_zero, beq_eq_false_iff_ne]; exact h
theorem ite_zero (a b : Word) : ite 0 a b = b := if_pos rfl
theorem ite_one (a b : Word) : ite 1 a b = a := if_neg (by decide)
theorem iszero_one : iszero 1 = 0 := rfl
theorem ite_of_ne {c : Word} (h : c ≠ 0) (a b : Word) : ite c a b = a := if_neg h

theorem iszero_iszero_bool (p : Bool) : iszero (iszero (bool p)) = bool p := by
  cases p <;> rfl

theorem iszero_not3 : Statements.iszero_not3 := fun _ => iszero_iszero_bool _
theorem iszero_not2Lt : Statements.iszero_not2Lt := fun _ _ => iszero_iszero_bool _
theorem iszero_not2Eq : Statements.iszero_not2Eq := fun _ _ => iszero_iszero_bool _
theorem iszero_not2 : Statements.iszero_not2 := by
  intro a
  by_cases h : a = 0
  · subst h; rfl
  · have : BitVec.ult 0 a = true := by
      simp only [BitVec.ult_iff_lt, BitVec.lt_def]; exact pos_of_ne_zero h
    rw [iszero_of_ne h, iszero_zero, lt, this]; rfl
theorem iszero_xor : Statements.iszero_xor := by
  intro a b
  apply bool_congr
  simp only [beq_iff_eq, xor]; exact BitVec.xor_eq_zero_iff
theorem iszero_sub : Statements.iszero_sub := by
  intro a b
  apply bool_congr
  simp only [beq_iff_eq, sub]; bv_omega
theorem iszero_or : Statements.iszero_or := by
  intro a b
  unfold iszero and or bool
  by_cases h : a = 0 <;> by_cases g : b = 0 <;> simp_all
theorem iszero_addLit : Statements.iszero_addLit := by
  intro k a
  apply bool_congr
  simp only [beq_iff_eq, sub, add]; bv_omega
theorem iszero_not : Statements.iszero_not := by
  intro a
  apply bool_congr
  simp only [beq_iff_eq, not]; bv_omega

/-- An odd word has an inverse, so it only takes zero to zero. -/
theorem mul_odd_eq_zero {k a : Word} (hk : k.toNat % 2 = 1) (h : k * a = 0) : a = 0 := by
  have z := congrArg BitVec.toNat h
  rw [BitVec.toNat_mul] at z
  have dv : 2 ^ 256 ∣ k.toNat * a.toNat := Nat.dvd_of_mod_eq_zero z
  have co : Nat.Coprime (2 ^ 256) k.toNat :=
    Nat.Coprime.pow_left 256 (by rw [Nat.Coprime, Nat.gcd_rec, hk, Nat.gcd_one_left])
  have := Nat.eq_zero_of_dvd_of_lt (co.dvd_of_dvd_mul_left dv) a.isLt
  exact BitVec.eq_of_toNat_eq this

theorem iszero_mulOdd : Statements.iszero_mulOdd := by
  intro k a hk
  have o : k.toNat % 2 = 1 := by
    have := congrArg BitVec.toNat hk
    rw [toNat_mod (by decide)] at this; exact this
  apply bool_congr
  simp only [beq_iff_eq, mul]
  exact ⟨mul_odd_eq_zero o, fun h => by subst h; exact BitVec.mul_zero⟩

theorem ite_false : Statements.ite_false := ite_zero
theorem ite_true : Statements.ite_true := fun _ a b h => ite_of_ne h a b
theorem ite_same : Statements.ite_same := by
  intro c a; unfold ite; split <;> rfl

/-- Case split on the condition `c`, in the scope of `intro`. -/
macro "cases_on" c:ident : tactic => `(tactic| (
  by_cases h : $c = 0
  · subst h; simp only [ite_zero, iszero_zero, ite_one, iszero_one]
  · simp only [ite_of_ne h, iszero_of_ne h, ite_zero, iszero_zero, iszero_one] ))

theorem ite_iszero : Statements.ite_iszero := by intro c a b; cases_on c
theorem ite_zeroOne : Statements.ite_zeroOne := by intro c; cases_on c
theorem ite_oneZero : Statements.ite_oneZero := by intro c; cases_on c
theorem ite_nestThen : Statements.ite_nestThen := by intro c a b d; cases_on c
theorem ite_nestElse : Statements.ite_nestElse := by intro c a b d; cases_on c
theorem ite_thenIsZero : Statements.ite_thenIsZero := by intro c a; cases_on c
theorem ite_elseIsZero : Statements.ite_elseIsZero := by intro c a; cases_on c
theorem ite_elseCond : Statements.ite_elseCond := by intro c a; cases_on c

theorem eqLit_add : Statements.eqLit_add := by
  intro k l a; apply bool_congr; simp only [beq_iff_eq, add, sub]; bv_omega
theorem eqLit_sub : Statements.eqLit_sub := by
  intro k l a; apply bool_congr; simp only [beq_iff_eq, sub]; bv_omega
theorem eqLit_xor : Statements.eqLit_xor := by
  intro k l a; apply bool_congr; simp only [beq_iff_eq, xor]
  constructor
  · intro h; subst h
    rw [BitVec.xor_comm l a, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro h; subst h
    rw [BitVec.xor_comm k l, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
theorem eqLit_not : Statements.eqLit_not := by
  intro k a; apply bool_congr; simp only [beq_iff_eq, not]; bv_omega

theorem eq_addAdd : Statements.eq_addAdd := by
  intro k a l b; apply bool_congr; simp only [beq_iff_eq, add, sub]; bv_omega
theorem eq_notNot : Statements.eq_notNot := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, not]; bv_omega
theorem eq_addLeft : Statements.eq_addLeft := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, add]; bv_omega
theorem eq_addRight : Statements.eq_addRight := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, add]; bv_omega
theorem eq_subLeft : Statements.eq_subLeft := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, sub]; bv_omega
theorem eq_litSame : Statements.eq_litSame := by intro k; simp [eq, bool]
theorem eq_litDiffer : Statements.eq_litDiffer := by intro k l h; simp [eq, bool, h]
theorem eq_zeroSub : Statements.eq_zeroSub := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, sub]; bv_omega
theorem eq_zeroXor : Statements.eq_zeroXor := by
  intro a b; apply bool_congr
  simp only [beq_iff_eq, xor]; exact eq_comm.trans BitVec.xor_eq_zero_iff
theorem eq_leftAdd : Statements.eq_leftAdd := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, add]; bv_omega
theorem eq_rightAdd : Statements.eq_rightAdd := by
  intro b a; apply bool_congr; simp only [beq_iff_eq, add]; bv_omega
theorem eq_leftSub : Statements.eq_leftSub := by
  intro a b; apply bool_congr; simp only [beq_iff_eq, sub]; bv_omega

theorem overflow_ltAdd : Statements.overflow_ltAdd := by
  intro a k h; apply bool_congr; simp only [BitVec.ult_iff_lt, add, sub]; bv_omega
theorem overflow_addLt : Statements.overflow_addLt := by
  intro k a h; apply bool_congr; simp only [BitVec.ult_iff_lt, add, sub]; bv_omega
theorem overflow_ltSub : Statements.overflow_ltSub := by
  intro a k h; apply bool_congr; simp only [BitVec.ult_iff_lt, sub]; bv_omega
theorem overflow_subLt : Statements.overflow_subLt := by
  intro a k h; apply bool_congr
  simp only [BitVec.ult_iff_lt, beq_iff_eq, lt, sub, bool_eq_zero, ← Bool.not_eq_true]; bv_omega

theorem lt_eq_zero {a b : Word} (h : ¬ a.toNat < b.toNat) : lt a b = 0 := by
  simp only [lt, bool_eq_zero, ← Bool.not_eq_true, BitVec.ult_iff_lt, BitVec.lt_def]; exact h

theorem mod_le (a b : Word) : (mod a b).toNat ≤ a.toNat := by
  by_cases h : b = 0
  · subst h; rw [mod_zero]; exact Nat.zero_le _
  · rw [toNat_mod h]; exact Nat.mod_le _ _

theorem overflow_roundDown : Statements.overflow_roundDown := by
  intro a b
  apply lt_eq_zero
  rw [toNat_sub (mod_le a b)]; omega

theorem ltSelf_lt : Statements.ltSelf_lt := fun _ => lt_eq_zero (Nat.lt_irrefl _)
theorem ltSelf_slt : Statements.ltSelf_slt := by
  intro a; rw [slt, bool_eq_zero, BitVec.slt, decide_eq_false_iff_not]; exact Int.lt_irrefl _
theorem ltSelf_gt : Statements.ltSelf_gt := fun _ _ => rfl
theorem ltSelf_sgt : Statements.ltSelf_sgt := fun _ _ => rfl
theorem ltSelf_geq : Statements.ltSelf_geq := by
  intro a b; apply bool_congr
  simp only [BitVec.ule_iff_le, BitVec.ult_iff_lt, beq_iff_eq, lt, bool_eq_zero, ← Bool.not_eq_true]
  bv_omega
theorem ltSelf_leq : Statements.ltSelf_leq := fun a b => ltSelf_geq b a

theorem compare_ltZero : Statements.compare_ltZero := fun _ => lt_eq_zero (Nat.not_lt_zero _)
theorem compare_maxLt : Statements.compare_maxLt := by
  intro a; apply lt_eq_zero
  show ¬ (2 ^ 256 - 1 < a.toNat); have := a.isLt; omega
theorem compare_ltOne : Statements.compare_ltOne := by
  intro a; apply bool_congr; simp only [BitVec.ult_iff_lt, beq_iff_eq]; bv_omega
theorem compare_sltMin : Statements.compare_sltMin := by
  intro a
  simp only [slt, bool_eq_zero, BitVec.slt, decide_eq_false_iff_not]
  exact Int.not_lt.2 (BitVec.le_toInt a)
theorem compare_maxSlt : Statements.compare_maxSlt := by
  intro a
  simp only [slt, bool_eq_zero, BitVec.slt, decide_eq_false_iff_not]
  exact Int.not_lt.2 (Int.le_sub_one_of_lt (BitVec.toInt_lt (x := a)))

end Hevm.Rules

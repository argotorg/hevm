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
  · subst h; rw [Hevm.mod_zero]; exact Nat.zero_le _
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

/-! ## Arithmetic -/

theorem maxWord_eq : (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Word)
    = BitVec.allOnes 256 := by decide +kernel

theorem getLsbD_max (i : Nat) : (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Word).getLsbD i
    = decide (i < 256) := by rw [maxWord_eq, BitVec.getLsbD_allOnes]
theorem getElem_max {i : Nat} (h : i < 256) :
    (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Word)[i] = true := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_max, decide_eq_true h]

theorem mod_by_one (a : Word) : mod a 1 = 0 := by
  rw [mod, if_neg (by decide)]; exact BitVec.umod_one
theorem mod_self (a : Word) : mod a a = 0 := by
  unfold mod; split
  · rfl
  · exact BitVec.umod_self
theorem zero_mod (a : Word) : mod 0 a = 0 := by
  unfold mod; split
  · rfl
  · exact BitVec.zero_umod
theorem mod_zero : Statements.mod_zero := fun _ => if_pos rfl
theorem mod_one : Statements.mod_one := mod_by_one
theorem mod_szero : Statements.mod_szero := fun _ => if_pos rfl
theorem mod_sone : Statements.mod_sone := by
  intro a; rw [smod, if_neg (by decide)]; exact BitVec.srem_one
theorem modSelf_mod : Statements.modSelf_mod := mod_self
theorem modSelf_smod : Statements.modSelf_smod := by
  intro a; unfold smod; split
  · rfl
  · exact BitVec.srem_self
theorem modSelf_zeroMod : Statements.modSelf_zeroMod := zero_mod
theorem modSelf_zeroSmod : Statements.modSelf_zeroSmod := by
  intro a; unfold smod; split
  · rfl
  · exact BitVec.zero_srem
theorem modSelf_mulmodL : Statements.modSelf_mulmodL := by intro a b; simp [mulmod]
theorem modSelf_mulmodR : Statements.modSelf_mulmodR := by intro a b; simp [mulmod]
theorem modSelf_mulmodZero : Statements.modSelf_mulmodZero := fun _ _ => if_pos rfl

theorem collect_addSubLit : Statements.collect_addSubLit := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_addSub : Statements.collect_addSub := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_subSubLit : Statements.collect_subSubLit := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_subSub : Statements.collect_subSub := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_litSubSub : Statements.collect_litSubSub := by intro _; intros; simp only [sub]; bv_omega
theorem collect_subLits : Statements.collect_subLits := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_subAdd : Statements.collect_subAdd := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_addSubR : Statements.collect_addSubR := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_addCancelR : Statements.collect_addCancelR := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_addCancelL : Statements.collect_addCancelL := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_subAddL : Statements.collect_subAddL := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_subAddR : Statements.collect_subAddR := by intro _; intros; simp only [add, sub]; bv_omega
theorem collect_subSubSelf : Statements.collect_subSubSelf := by intro _; intros; simp only [sub]; bv_omega
theorem collect_addAdd : Statements.collect_addAdd := by intro _; intros; simp only [add]; bv_omega

theorem add_not_self (a : Word) : a + ~~~a = BitVec.allOnes 256 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_allOnes]; omega
theorem collect_addNot : Statements.collect_addNot := fun a => (add_not_self a).trans maxWord_eq.symm
theorem collect_notAdd : Statements.collect_notAdd := fun a => (BitVec.add_comm _ _).trans ((add_not_self a).trans maxWord_eq.symm)
theorem collect_mulAdd : Statements.collect_mulAdd := fun _ _ _ => BitVec.mul_add
theorem collect_mulMul : Statements.collect_mulMul := fun k l a => (BitVec.mul_assoc k l a).symm

theorem getElem_max' {i : Nat} (h : i < 256) : (115792089237316195423570985008687907853269984665640564039457584007913129639935#256)[i] = true :=
  getElem_max h
theorem getLsbD_max' (i : Nat) : (115792089237316195423570985008687907853269984665640564039457584007913129639935#256).getLsbD i = decide (i < 256) :=
  getLsbD_max i

/-- Bitwise operations agree if they agree on every bit. -/
macro "bitwise_goal" : tactic => `(tactic| (
  simp only [and, or, xor, not]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not,
    getElem_max, getElem_max', BitVec.getElem_zero, BitVec.ofNat_eq_ofNat]
  try grind ))

macro "bitwise" : tactic => `(tactic| (intro _; intros; bitwise_goal))

theorem collect_andAnd : Statements.collect_andAnd := by bitwise
theorem collect_xorCancel1 : Statements.collect_xorCancel1 := by bitwise
theorem collect_xorCancel2 : Statements.collect_xorCancel2 := by bitwise
theorem collect_xorCancel3 : Statements.collect_xorCancel3 := by bitwise
theorem collect_xorCancel4 : Statements.collect_xorCancel4 := by bitwise
theorem collect_orDup1 : Statements.collect_orDup1 := by bitwise
theorem collect_orDup2 : Statements.collect_orDup2 := by bitwise
theorem collect_andDup1 : Statements.collect_andDup1 := by bitwise
theorem collect_andDup2 : Statements.collect_andDup2 := by bitwise
theorem collect_orNot : Statements.collect_orNot := by bitwise
theorem collect_notOr : Statements.collect_notOr := by bitwise
theorem collect_xorNot : Statements.collect_xorNot := by bitwise
theorem collect_notXor : Statements.collect_notXor := by bitwise
theorem collect_xorXor : Statements.collect_xorXor := by bitwise

theorem sum_cancelL : Statements.sum_cancelL := by intro _; intros; simp only [add, sub]; bv_omega
theorem sum_cancelR : Statements.sum_cancelR := by intro _; intros; simp only [add, sub]; bv_omega
theorem addSub_subSubL : Statements.addSub_subSubL := by intro _; intros; simp only [add, sub]; bv_omega
theorem addSub_subSubR : Statements.addSub_subSubR := by intro _; intros; simp only [add, sub]; bv_omega
theorem addSub_addNot : Statements.addSub_addNot := by intro _; intros; simp only [add, sub, not]; bv_omega
theorem addSub_subNot : Statements.addSub_subNot := by intro _; intros; simp only [add, sub, not]; bv_omega
theorem addSub_addZero : Statements.addSub_addZero := by intro _; intros; simp only [add]; bv_omega
theorem addSub_zeroAdd : Statements.addSub_zeroAdd := by intro _; intros; simp only [add]; bv_omega
theorem xorNot_notAdd : Statements.xorNot_notAdd := by intro _; intros; simp only [add, sub, not]; bv_omega
theorem xorNot_notSub : Statements.xorNot_notSub := by intro _; intros; simp only [add, sub, not]; bv_omega

theorem xorNot_same : Statements.xorNot_same := by bitwise
theorem xorNot_zeroXor : Statements.xorNot_zeroXor := by bitwise
theorem xorNot_maxXor : Statements.xorNot_maxXor := by bitwise
theorem xorNot_notNot : Statements.xorNot_notNot := by bitwise
theorem xorNot_notXor : Statements.xorNot_notXor := by bitwise
theorem andOr_andOr1 : Statements.andOr_andOr1 := by bitwise
theorem andOr_andOr2 : Statements.andOr_andOr2 := by bitwise
theorem andOr_andSame : Statements.andOr_andSame := by bitwise
theorem andOr_andNot : Statements.andOr_andNot := by bitwise
theorem andOr_notAnd : Statements.andOr_notAnd := by bitwise
theorem andOr_zeroAnd : Statements.andOr_zeroAnd := by bitwise
theorem andOr_andZero : Statements.andOr_andZero := by bitwise
theorem andOr_maxAnd : Statements.andOr_maxAnd := by bitwise
theorem andOr_andMax : Statements.andOr_andMax := by bitwise
theorem andOr_orAnd1 : Statements.andOr_orAnd1 := by bitwise
theorem andOr_orAnd2 : Statements.andOr_orAnd2 := by bitwise
theorem andOr_orSame : Statements.andOr_orSame := by bitwise
theorem andOr_zeroOr : Statements.andOr_zeroOr := by bitwise
theorem andOr_orZero : Statements.andOr_orZero := by bitwise
theorem andOr_maxOr : Statements.andOr_maxOr := by bitwise
theorem andOr_orMax : Statements.andOr_orMax := by bitwise

theorem mulDiv_maxSame : Statements.mulDiv_maxSame := fun _ => ite_self _
theorem mulDiv_minSame : Statements.mulDiv_minSame := fun _ => ite_self _
theorem mulDiv_zeroMin : Statements.mulDiv_zeroMin := fun _ => if_pos (Nat.zero_le _)
theorem mulDiv_zeroMul : Statements.mulDiv_zeroMul := fun _ => BitVec.zero_mul
theorem mulDiv_oneMul : Statements.mulDiv_oneMul := fun a => BitVec.one_mul a
theorem mulDiv_maxMul : Statements.mulDiv_maxMul := by
  intro a
  rw [maxWord_eq, mul, sub, ← BitVec.neg_one_eq_allOnes, BitVec.neg_mul, BitVec.one_mul]
  exact (BitVec.zero_sub _).symm
theorem mulDiv_zeroDiv : Statements.mulDiv_zeroDiv := by
  intro a; apply BitVec.eq_of_toNat_eq; rw [toNat_div]; exact Nat.zero_div _
theorem mulDiv_divZero : Statements.mulDiv_divZero := fun _ => if_pos rfl
theorem mulDiv_divOne : Statements.mulDiv_divOne := by
  intro a; apply BitVec.eq_of_toNat_eq; rw [toNat_div]; exact Nat.div_one _
theorem mulDiv_zeroSdiv : Statements.mulDiv_zeroSdiv := by
  intro a; unfold sdiv; split
  · rfl
  · exact BitVec.zero_sdiv
theorem mulDiv_sdivZero : Statements.mulDiv_sdivZero := fun _ => if_pos rfl
theorem mulDiv_sdivOne : Statements.mulDiv_sdivOne := by
  intro a; rw [sdiv, if_neg (by decide)]; exact BitVec.sdiv_one
theorem mulDiv_divDivBig : Statements.mulDiv_divDivBig := by
  intro a k l hl h
  have hl' := pos_of_ne_zero hl
  rw [BitVec.lt_def, toNat_div, maxWord_eq, BitVec.toNat_allOnes, Nat.div_lt_iff_lt_mul hl'] at h
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_div, Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt (by have := a.isLt; omega)
theorem mulDiv_divDiv : Statements.mulDiv_divDiv := by
  intro a k l _ hl h
  have hl' := pos_of_ne_zero hl
  rw [BitVec.le_def, toNat_div, maxWord_eq, BitVec.toNat_allOnes, Nat.le_div_iff_mul_le hl'] at h
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_div, toNat_div, Nat.div_div_eq_div_mul, toNat_mul (by omega)]

/-! ## Shifts -/

theorem shl_lt {k : Word} (h : k < 256) (a : Word) : shl k a = a <<< k.toNat :=
  if_neg (Nat.not_le.2 h)
theorem shr_lt {k : Word} (h : k < 256) (a : Word) : shr k a = a >>> k.toNat :=
  if_neg (Nat.not_le.2 h)

theorem toNat_addLt {k l : Word} (hk : k < 256) (hl : l < 256) :
    (add k l).toNat = k.toNat + l.toNat := by
  have hk : k.toNat < 256 := hk
  have hl : l.toNat < 256 := hl
  exact toNat_add (by omega)

theorem sub_lt {k l : Word} (hk : k < 256) (h : l < k) : sub k l < 256 := by
  have hk : k.toNat < 256 := hk
  have h' : l.toNat < k.toNat := h
  show (sub k l).toNat < 256
  rw [toNat_sub (Nat.le_of_lt h)]; omega

theorem sshiftRight_big {n : Nat} (h : 255 ≤ n) (a : Word) :
    a.sshiftRight n = if a.msb then BitVec.allOnes 256 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  have e : n + i < 256 → n + i = 255 := by omega
  cases g : a.getLsbD (256 - 1)
  · rw [if_neg Bool.false_ne_true, show BitVec.getLsbD (0 : Word) i = false from BitVec.getLsbD_zero]; grind
  · rw [if_pos rfl, BitVec.getLsbD_allOnes]; grind

theorem sar_eq (s a : Word) : sar s a = a.sshiftRight s.toNat := by
  unfold sar
  split
  · rename_i h; exact (sshiftRight_big h a).symm
  · rfl

theorem shiftOut_shl : Statements.shiftOut_shl := fun _ _ h => if_pos h
theorem shiftOut_shr : Statements.shiftOut_shr := fun _ _ h => if_pos h
theorem shiftOut_shrShr : Statements.shiftOut_shrShr := by
  intro k l a hk hl h
  rw [shr_lt hl, shr_lt hk, shr_lt h, toNat_addLt hk hl, Nat.add_comm]
  exact (BitVec.shiftRight_add ..).symm
theorem shift_shlShl : Statements.shift_shlShl := by
  intro k l a hk hl h
  rw [shl_lt hl, shl_lt hk, shl_lt h, toNat_addLt hk hl, Nat.add_comm]
  exact (BitVec.shiftLeft_add ..).symm
theorem shift_sarSar : Statements.shift_sarSar := by
  intro k l a hk hl
  have e := toNat_addLt hk hl
  rw [sar_eq, sar_eq, sar_eq, ← BitVec.sshiftRight_add]
  unfold umin
  split
  · rename_i h
    have h : 255 ≤ (add k l).toNat := h
    rw [sshiftRight_big (by omega), sshiftRight_big (n := BitVec.toNat 255) (by decide)]
  · rw [e, Nat.add_comm]

/-- Shift rules with a mask, bit by bit. -/
macro "masked" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    getLsbD_max, getLsbD_max'] ))

theorem shift_shlShrMore : Statements.shift_shlShrMore := by
  intro k l a hk hl h
  have h' : l.toNat < k.toNat := h
  rw [shr_lt hl, shl_lt hk, shl_lt hk, shl_lt (sub_lt hk h), toNat_sub (Nat.le_of_lt h)]
  masked; grind
theorem shift_shlShrLess : Statements.shift_shlShrLess := by
  intro k l a hk hl h
  have h' : k.toNat < l.toNat := h
  rw [shr_lt hl, shl_lt hk, shl_lt hk, shr_lt (sub_lt hl h), toNat_sub (Nat.le_of_lt h)]
  masked; grind
theorem shift_shrShlMore : Statements.shift_shrShlMore := by
  intro k l a hk hl h
  have h' : l.toNat < k.toNat := h
  rw [shl_lt hl, shr_lt hk, shr_lt hk, shr_lt (sub_lt hk h), toNat_sub (Nat.le_of_lt h)]
  masked; grind
theorem shift_shrShlLess : Statements.shift_shrShlLess := by
  intro k l a hk hl h
  have h' : k.toNat < l.toNat := h
  rw [shl_lt hl, shr_lt hk, shr_lt hk, shl_lt (sub_lt hl h), toNat_sub (Nat.le_of_lt h)]
  masked; grind
theorem shift_shlShr : Statements.shift_shlShr := by
  intro k a hk
  rw [shr_lt hk, shl_lt hk, shl_lt hk]
  masked; grind
theorem shift_shrShl : Statements.shift_shrShl := by
  intro k a hk
  rw [shl_lt hk, shr_lt hk, shr_lt hk]
  masked; grind
theorem shift_shrMul : Statements.shift_shrMul := by
  intro k l a hk hl
  have e : mul l a = shl k a := by
    apply BitVec.eq_of_toNat_eq
    rw [hl, shl_lt hk, shl_lt hk, mul, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, show BitVec.toNat (1 : Word) = 1 from rfl, Nat.one_mul,
      Nat.mod_mul_mod, Nat.mul_comm]
  rw [e]; exact shift_shrShl k a hk
theorem shift_shlBy0 : Statements.shift_shlBy0 := fun _ => BitVec.shiftLeft_zero ..
theorem shift_shl0 : Statements.shift_shl0 := by
  intro a; unfold shl; split
  · rfl
  · exact BitVec.zero_shiftLeft ..
theorem shift_shrBy0 : Statements.shift_shrBy0 := fun _ => BitVec.ushiftRight_zero ..
theorem shift_shr0 : Statements.shift_shr0 := by
  intro a; unfold shr; split
  · rfl
  · exact BitVec.zero_ushiftRight ..
theorem shift_sarMax : Statements.shift_sarMax := by
  intro a
  rw [sar_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, getLsbD_max, getLsbD_max, getLsbD_max]
  grind
theorem shift_sarBy0 : Statements.shift_sarBy0 := by
  intro a; rw [sar_eq]; exact BitVec.sshiftRight_zero
theorem shift_sar0 : Statements.shift_sar0 := by
  intro a; rw [sar_eq]; exact BitVec.zero_sshiftRight

theorem sex_bit {b : Word} (h : ¬ 32 ≤ b.toNat) (x : Word) {i : Nat} (hi : i < 256) :
    (sex b x).getLsbD i = x.getLsbD (min i (b.toNat * 8 + 7)) := by
  have low : ∀ j, (BitVec.allOnes 256 >>> (256 - (b.toNat * 8 + 7))).getLsbD j
      = decide (j < b.toNat * 8 + 7) := by
    intro j; rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    exact decide_eq_decide.2 (by omega)
  rw [sex, if_neg h]
  dsimp only
  split <;> rename_i s <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, low, hi] <;>
    by_cases g : i < b.toNat * 8 + 7 <;>
    simp_all [Nat.min_def] <;> grind

theorem sex_twice : Statements.sex_twice := by
  intro b x
  by_cases h : 32 ≤ b.toNat
  · rw [sex, if_pos h]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [sex_bit h _ hi, sex_bit h _ (by omega), sex_bit h _ hi]
    congr 1; omega
theorem sex_zero : Statements.sex_zero := by
  intro b
  by_cases h : 32 ≤ b.toNat
  · rw [sex, if_pos h]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [sex_bit h _ hi]; simp

/-! ## Exponentiation -/

theorem exp_two : Statements.exp_two := by
  intro a
  apply BitVec.eq_of_toNat_eq
  unfold exp shl
  rw [BitVec.toNat_ofNat]
  split
  · rename_i h; exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)
  · rw [BitVec.toNat_shiftLeft, show BitVec.toNat (1 : Word) = 1 from rfl, Nat.one_shiftLeft]; rfl

theorem exp_byteShift {o : Word} (h : o.toNat < 32) : exp 256 o = shl (mul 8 o) 1 := by
  have e : (mul 8 o).toNat = 8 * o.toNat :=
    toNat_mul (show 8 * o.toNat < 2 ^ 256 by omega)
  rw [← show exp 2 (mul 8 o) = _ from exp_two _]
  unfold exp
  rw [e, show BitVec.toNat (256 : Word) = 2 ^ 8 from rfl, ← Nat.pow_mul]; rfl

theorem mod_lt (a : Word) {b : Word} (h : b ≠ 0) : (mod a b).toNat < b.toNat := by
  rw [toNat_mod h]; exact Nat.mod_lt _ (pos_of_ne_zero h)

theorem exp_zero : Statements.exp_zero := fun _ => rfl
theorem exp_one : Statements.exp_one := by
  intro a; unfold exp
  rw [show BitVec.toNat (1 : Word) = 1 from rfl, Nat.pow_one]; exact BitVec.ofNat_toNat ..
theorem exp_oneExp : Statements.exp_oneExp := by
  intro a; unfold exp
  rw [show BitVec.toNat (1 : Word) = 1 from rfl, Nat.one_pow]; rfl
theorem exp_mulMod : Statements.exp_mulMod := by
  intro k a l hk h g
  apply exp_byteShift
  have hk' := pos_of_ne_zero hk
  rw [BitVec.lt_def, toNat_div, maxWord_eq, BitVec.toNat_allOnes, Nat.lt_div_iff_mul_lt hk'] at g
  have p : k.toNat * l.toNat < 2 ^ 256 := by rw [Nat.mul_comm]; omega
  have h : (mul k l).toNat ≤ 32 := h
  rw [toNat_mul p] at h
  by_cases z : l = 0
  · subst z; rw [Hevm.mod_zero]; simp [mul]
  · have m := Nat.mul_lt_mul_of_pos_left (mod_lt a z) hk'
    rw [toNat_mul (by omega)]; omega
theorem exp_mod : Statements.exp_mod := fun a => exp_byteShift (mod_lt a (by decide))
theorem exp_mulAnd : Statements.exp_mulAnd := by
  intro k l a hk hl h
  apply exp_byteShift
  have hk : k.toNat < 32 := hk
  have hl : l.toNat < 32 := hl
  have p := Nat.mul_lt_mul'' hk hl
  have h : (mul k l).toNat < 32 := h
  rw [toNat_mul (by omega)] at h
  have m : k.toNat * (and l a).toNat ≤ k.toNat * l.toNat :=
    Nat.mul_le_mul_left _ (by rw [and, BitVec.toNat_and]; exact Nat.and_le_left)
  rw [toNat_mul (by omega)]; omega
theorem exp_and : Statements.exp_and := by
  intro l a hl
  apply exp_byteShift
  have hl : l.toNat < 32 := hl
  have : (and l a).toNat ≤ l.toNat := by rw [and, BitVec.toNat_and]; exact Nat.and_le_left
  omega


theorem eq_zero : Statements.eq_zero := by
  intro a; apply bool_congr; simp only [beq_iff_eq]; exact eq_comm
theorem eq_same : Statements.eq_same := by intro a; simp [eq, bool]
theorem overflow_maxGeq : Statements.overflow_maxGeq := by
  intro k a l h
  apply lt_eq_zero
  have h : l.toNat ≤ k.toNat := h
  unfold umax; split
  · rename_i g; have g : k.toNat ≤ a.toNat := g; omega
  · omega
theorem overflow_maxLt : Statements.overflow_maxLt := by
  intro k a l h
  apply bool_congr; simp only [BitVec.ult_iff_lt]
  unfold umax; split <;> bv_omega
theorem addSub_subSame : Statements.addSub_subSame := fun _ => BitVec.sub_self _
theorem addSub_subZero : Statements.addSub_subZero := fun _ => BitVec.sub_zero _
theorem modSelf_addmodL : Statements.modSelf_addmodL := by
  intro a b; unfold addmod mod; split
  · rfl
  · apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]
theorem modSelf_addmodR : Statements.modSelf_addmodR := by
  intro a b; unfold addmod mod; split
  · rfl
  · apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]
theorem modSelf_addmodZero : Statements.modSelf_addmodZero := fun _ _ => if_pos rfl

/-! ## Propositions -/

/-- Linear facts about words, with `ite` and `umax` split into cases. -/
macro "linear" : tactic => `(tactic| (
  intro _
  intros
  try simp only [add, sub, not] at *
  try unfold ite
  try unfold umax
  try split
  all_goals try simp only [iff_true, iff_false]
  all_goals first | bv_omega | grind ))

theorem order_gt : Statements.order_gt := by linear
theorem order_geq : Statements.order_geq := by linear
theorem order_ltZero : Statements.order_ltZero := by linear
theorem order_zeroLeq : Statements.order_zeroLeq := by linear
theorem order_leqMax : Statements.order_leqMax := by linear
theorem order_maxLt : Statements.order_maxLt := by linear
theorem order_ltSelf : Statements.order_ltSelf := by linear
theorem order_leqSelf : Statements.order_leqSelf := by linear
theorem order_litLt : Statements.order_litLt := by linear
theorem order_litGeq : Statements.order_litGeq := by linear
theorem order_litLeq : Statements.order_litLeq := by linear
theorem order_litGt : Statements.order_litGt := by linear

theorem bound_leqMaxL : Statements.bound_leqMaxL := by linear
theorem bound_leqMaxR : Statements.bound_leqMaxR := by linear
theorem bound_subLeq : Statements.bound_subLeq := by linear
theorem bound_leqZero : Statements.bound_leqZero := by linear
theorem bound_maxLitLt : Statements.bound_maxLitLt := by linear
theorem bound_ltAdd : Statements.bound_ltAdd := by linear
theorem bound_leqAdd : Statements.bound_leqAdd := by linear
theorem bound_addLt : Statements.bound_addLt := by linear
theorem bound_addLeq : Statements.bound_addLeq := by linear
theorem bound_ltSub : Statements.bound_ltSub := by linear
theorem bound_leqSub : Statements.bound_leqSub := by linear
theorem bound_subLt : Statements.bound_subLt := by linear

theorem iteOrder_eqIteBoth : Statements.iteOrder_eqIteBoth := by linear
theorem iteOrder_eqIteNone : Statements.iteOrder_eqIteNone := by linear
theorem iteOrder_eqIteThen : Statements.iteOrder_eqIteThen := by linear
theorem iteOrder_eqIteElse : Statements.iteOrder_eqIteElse := by linear
theorem iteOrder_ltIteBoth : Statements.iteOrder_ltIteBoth := by linear
theorem iteOrder_ltIteNone : Statements.iteOrder_ltIteNone := by linear
theorem iteOrder_ltIteThen : Statements.iteOrder_ltIteThen := by linear
theorem iteOrder_ltIteElse : Statements.iteOrder_ltIteElse := by linear
theorem iteOrder_iteLtBoth : Statements.iteOrder_iteLtBoth := by linear
theorem iteOrder_iteLtNone : Statements.iteOrder_iteLtNone := by linear
theorem iteOrder_iteLtThen : Statements.iteOrder_iteLtThen := by linear
theorem iteOrder_iteLtElse : Statements.iteOrder_iteLtElse := by linear
theorem iteOrder_leqIteBoth : Statements.iteOrder_leqIteBoth := by linear
theorem iteOrder_leqIteNone : Statements.iteOrder_leqIteNone := by linear
theorem iteOrder_leqIteThen : Statements.iteOrder_leqIteThen := by linear
theorem iteOrder_leqIteElse : Statements.iteOrder_leqIteElse := by linear
theorem iteOrder_iteLeqBoth : Statements.iteOrder_iteLeqBoth := by linear
theorem iteOrder_iteLeqNone : Statements.iteOrder_iteLeqNone := by linear
theorem iteOrder_iteLeqThen : Statements.iteOrder_iteLeqThen := by linear
theorem iteOrder_iteLeqElse : Statements.iteOrder_iteLeqElse := by linear
theorem iteOrder_eqThen : Statements.iteOrder_eqThen := by linear
theorem iteOrder_eqNotThen : Statements.iteOrder_eqNotThen := by linear
theorem iteOrder_eqElse : Statements.iteOrder_eqElse := by linear
theorem iteOrder_eqNotElse : Statements.iteOrder_eqNotElse := by linear

theorem zero_lt_bool (p : Bool) : 0 < bool p ↔ 1 = bool p := by cases p <;> decide
theorem zero_iszero_bool (p : Bool) : 0 = iszero (bool p) ↔ 1 = bool p := by cases p <;> decide
theorem not_one_bool (p : Bool) : ¬ 1 = bool p ↔ 0 = bool p := by cases p <;> decide
theorem not_zero_bool (p : Bool) : ¬ 0 = bool p ↔ 1 = bool p := by cases p <;> decide
theorem one_bool {p : Bool} : 1 = bool p ↔ p = true := by cases p <;> decide
theorem zero_bool {p : Bool} : 0 = bool p ↔ ¬ p = true := by cases p <;> decide

theorem iteOrder_ltBoolLt : Statements.iteOrder_ltBoolLt := fun _ _ => zero_lt_bool _
theorem iteOrder_ltBoolSlt : Statements.iteOrder_ltBoolSlt := fun _ _ => zero_lt_bool _
theorem iteOrder_ltBoolEq : Statements.iteOrder_ltBoolEq := fun _ _ => zero_lt_bool _
theorem iteOrder_ltBoolIsZero : Statements.iteOrder_ltBoolIsZero := fun _ => zero_lt_bool _
theorem propEq_zeroIsZeroLt : Statements.propEq_zeroIsZeroLt := fun _ _ => zero_iszero_bool _
theorem propEq_zeroIsZeroSlt : Statements.propEq_zeroIsZeroSlt := fun _ _ => zero_iszero_bool _
theorem propEq_zeroIsZeroEq : Statements.propEq_zeroIsZeroEq := fun _ _ => zero_iszero_bool _
theorem propEq_zeroIsZeroIsZero : Statements.propEq_zeroIsZeroIsZero := fun _ => zero_iszero_bool _
theorem propLogic_notOneLt : Statements.propLogic_notOneLt := fun _ _ => not_one_bool _
theorem propLogic_notOneSlt : Statements.propLogic_notOneSlt := fun _ _ => not_one_bool _
theorem propLogic_notOneEq : Statements.propLogic_notOneEq := fun _ _ => not_one_bool _
theorem propLogic_notOneIsZero : Statements.propLogic_notOneIsZero := fun _ => not_one_bool _
theorem propLogic_notZeroLt : Statements.propLogic_notZeroLt := fun _ _ => not_zero_bool _
theorem propLogic_notZeroSlt : Statements.propLogic_notZeroSlt := fun _ _ => not_zero_bool _
theorem propLogic_notZeroEq : Statements.propLogic_notZeroEq := fun _ _ => not_zero_bool _
theorem propLogic_notZeroIsZero : Statements.propLogic_notZeroIsZero := fun _ => not_zero_bool _

theorem propEq_add : Statements.propEq_add := by linear
theorem propEq_sub : Statements.propEq_sub := by linear
theorem propEq_not : Statements.propEq_not := by linear
theorem propEq_addAdd : Statements.propEq_addAdd := by linear
theorem propEq_notNot : Statements.propEq_notNot := by linear
theorem propEq_zeroSub : Statements.propEq_zeroSub := by linear
theorem propEq_selfAdd : Statements.propEq_selfAdd := by linear
theorem propEq_xor : Statements.propEq_xor := by
  intro k l a
  have h : ∀ {x y : Word}, 1 = eq x y ↔ x = y := one_bool.trans beq_iff_eq
  have e := eqLit_xor k l a
  exact ⟨fun x => h.1 (e ▸ h.2 x), fun x => h.1 (e.symm ▸ h.2 x)⟩
theorem propEq_oneEq : Statements.propEq_oneEq := fun _ _ => one_bool.trans beq_iff_eq
theorem propEq_oneLt : Statements.propEq_oneLt := fun _ _ => one_bool.trans BitVec.ult_iff_lt
theorem propEq_oneIsZero : Statements.propEq_oneIsZero := fun _ => (one_bool.trans beq_iff_eq).trans eq_comm
theorem propEq_zeroIsZero : Statements.propEq_zeroIsZero := fun _ => (zero_bool.trans (not_congr beq_iff_eq)).trans (not_congr eq_comm)
theorem propEq_zeroEq : Statements.propEq_zeroEq := fun _ _ => zero_bool.trans (not_congr beq_iff_eq)
theorem propEq_zeroLt : Statements.propEq_zeroLt := fun _ _ => (zero_bool.trans (not_congr BitVec.ult_iff_lt)).trans BitVec.not_lt
theorem propEq_zeroOr : Statements.propEq_zeroOr := by
  intro a b
  exact eq_comm.trans (BitVec.or_eq_zero_iff.trans (and_congr eq_comm eq_comm))

theorem propLogic_leqOrZero : Statements.propLogic_leqOrZero := by linear
theorem propLogic_zeroOrLeq : Statements.propLogic_zeroOrLeq := by linear
theorem propLogic_leqOrGt : Statements.propLogic_leqOrGt := by linear
theorem propLogic_notGt : Statements.propLogic_notGt := by linear
theorem propLogic_notGeq : Statements.propLogic_notGeq := by linear
theorem propLogic_notLt : Statements.propLogic_notLt := by linear
theorem propLogic_notLeq : Statements.propLogic_notLeq := by linear

theorem propLogic_orNotAnd : Statements.propLogic_orNotAnd := by intro _; grind
theorem propLogic_orAndNot : Statements.propLogic_orAndNot := by intro _; grind
theorem propLogic_notNot : Statements.propLogic_notNot := by intro _; grind
theorem propLogic_notAnd : Statements.propLogic_notAnd := by intro _; grind
theorem propLogic_notOr : Statements.propLogic_notOr := by intro _; grind
theorem propLogic_falseAnd : Statements.propLogic_falseAnd := by intro _; grind
theorem propLogic_andFalse : Statements.propLogic_andFalse := by intro _; grind
theorem propLogic_trueAnd : Statements.propLogic_trueAnd := by intro _; grind
theorem propLogic_andTrue : Statements.propLogic_andTrue := by intro _; grind
theorem propLogic_trueOr : Statements.propLogic_trueOr := by intro _; grind
theorem propLogic_orTrue : Statements.propLogic_orTrue := by intro _; grind
theorem propLogic_orFalse : Statements.propLogic_orFalse := by intro _; grind
theorem propLogic_falseOr : Statements.propLogic_falseOr := by intro _; grind
theorem propLogic_andOrL : Statements.propLogic_andOrL := by intro _; grind
theorem propLogic_andOrR : Statements.propLogic_andOrR := by intro _; grind
theorem propLogic_orAndL : Statements.propLogic_orAndL := by intro _; grind
theorem propLogic_orAndR : Statements.propLogic_orAndR := by intro _; grind
theorem propLogic_implTrue : Statements.propLogic_implTrue := by intro _; grind
theorem propLogic_trueImpl : Statements.propLogic_trueImpl := by intro _; grind
theorem propLogic_falseImpl : Statements.propLogic_falseImpl := by intro _; grind
theorem propLogic_implSelf : Statements.propLogic_implSelf := by intro _; grind
theorem propLogic_notTrue : Statements.propLogic_notTrue := not_true
theorem propLogic_notFalse : Statements.propLogic_notFalse := not_false_iff


/-! ## Powers of two -/

theorem low_mask (m : Nat) : m &&& (m+1) = 0 → ∃ k, m + 1 = 2^k := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro h
    by_cases z : m = 0
    · exact ⟨0, by simp [z]⟩
    have d : (m / 2) &&& ((m+1) / 2) = 0 := by
      rw [← Nat.and_div_two, h]
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · have : (m+1)/2 = m/2 := by omega
      rw [this, Nat.and_self] at d; omega
    · have q : (m+1)/2 = m/2 + 1 := by omega
      rw [q] at d
      obtain ⟨k, hk⟩ := ih (m/2) (by omega) d
      exact ⟨k+1, by rw [Nat.pow_succ]; omega⟩

theorem masked_sub (t m r : Word) (h : m &&& (m+1) = 0) (hr : r ≤ t &&& m) :
    ¬ ((t &&& m) < (m &&& (t - r))) := by
  rw [BitVec.and_comm m (t - r)]
  rw [BitVec.le_def, BitVec.toNat_and] at hr
  rw [BitVec.lt_def, BitVec.toNat_and, BitVec.toNat_and]
  have hrt : r.toNat ≤ t.toNat := Nat.le_trans hr Nat.and_le_left
  have hs : (t - r).toNat = t.toNat - r.toNat := by
    rw [BitVec.toNat_sub]; have := t.isLt; have := r.isLt; omega
  rw [hs]
  have mk : ∃ k, m.toNat + 1 = 2^k := by
    by_cases w : m.toNat + 1 = 2^256
    · exact ⟨256, w⟩
    · apply low_mask
      have hm := m.isLt
      have s : (m+1).toNat = m.toNat + 1 := by
        rw [BitVec.toNat_add]; show (m.toNat + 1) % 2^256 = _; omega
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, s] at this; exact this
  obtain ⟨k, hk⟩ := mk
  have e : m.toNat = 2^k - 1 := by omega
  rw [e, Nat.and_two_pow_sub_one_eq_mod] at hr
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hp : 0 < 2^k := Nat.two_pow_pos k
  have hl := Nat.mod_lt t.toNat hp
  have dv := Nat.div_add_mod t.toNat (2^k)
  have : t.toNat - r.toNat = 2^k * (t.toNat / 2^k) + (t.toNat % 2^k - r.toNat) := by omega
  have lo : t.toNat % 2^k - r.toNat < 2^k := by omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt lo]; omega


theorem overflow_roundDownMasked : Statements.overflow_roundDownMasked := by
  intro k a b h
  apply lt_eq_zero
  have e : and k a = a &&& k := BitVec.and_comm k a
  have := masked_sub a k (mod (a &&& k) b) h (mod_le _ _)
  rw [e]; exact this
theorem overflow_roundDownMasked2 : Statements.overflow_roundDownMasked2 := by
  intro k a b h
  apply lt_eq_zero
  have e : and k a = (a &&& k) &&& k := by
    rw [BitVec.and_assoc, BitVec.and_self]; exact BitVec.and_comm k a
  have := masked_sub (a &&& k) k (mod ((a &&& k) &&& k) b) h (mod_le _ _)
  rw [e]
  rw [show (a &&& k) &&& k = a &&& k by rw [BitVec.and_assoc, BitVec.and_self]] at *
  exact this

theorem power_of_two {k : Word} (hk : k ≠ 0) (h : and k (sub k 1) = 0) :
    ∃ n, n < 256 ∧ k.toNat = 2 ^ n := by
  have pos := pos_of_ne_zero hk
  have s : (sub k 1).toNat = k.toNat - 1 := toNat_sub (show 1 ≤ k.toNat from pos)
  have z := congrArg BitVec.toNat h
  rw [and, BitVec.toNat_and, s, Nat.and_comm] at z
  obtain ⟨n, hn⟩ := low_mask (k.toNat - 1)
    (by rw [Nat.sub_add_cancel pos]; exact z)
  rw [Nat.sub_add_cancel pos] at hn
  refine ⟨n, ?_, hn⟩
  have := k.isLt
  rw [hn] at this
  exact (Nat.pow_lt_pow_iff_right (by decide)).1 this

theorem ne_zero_of_one_lt {k : Word} (h : 1 < k) : k ≠ 0 := by
  intro z; subst z; exact absurd h (by decide)

theorem power_mod : Statements.power_mod := by
  intro a k h1 h
  have nz := ne_zero_of_one_lt h1
  obtain ⟨n, _, hn⟩ := power_of_two nz h
  apply BitVec.eq_of_toNat_eq
  rw [toNat_mod nz, and, BitVec.toNat_and, toNat_sub (show 1 ≤ k.toNat from pos_of_ne_zero nz), hn,
    Nat.and_comm, show BitVec.toNat (1 : Word) = 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem clz_power {k : Word} {n : Nat} (h : k.toNat = 2 ^ n) : (clz k).toNat = 255 - n ∧ n < 256 := by
  have nz : k ≠ 0#256 := by
    intro z; subst z; exact absurd h (Nat.ne_of_lt (Nat.two_pow_pos n))
  have l := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) nz
  have u := BitVec.toNat_lt_two_pow_sub_clz (x := k)
  rw [h] at l u
  have l := (Nat.pow_le_pow_iff_right (by decide)).1 l
  have u := (Nat.pow_lt_pow_iff_right (by decide)).1 u
  unfold clz; omega

/-- The exponent of a power of two, as the rules write it. -/
theorem toNat_log2 {k : Word} {n : Nat} (h : k.toNat = 2 ^ n) : (sub 255 (clz k)).toNat = n := by
  obtain ⟨c, hn⟩ := clz_power h
  rw [toNat_sub (by rw [BitVec.le_def, c]; show 255 - n ≤ 255; omega), c]
  show 255 - (255 - n) = n; omega

theorem div_power {k : Word} (hk : k ≠ 0) (h : and k (sub k 1) = 0) (a : Word) :
    div a k = shr (sub 255 (clz k)) a := by
  obtain ⟨n, _, hn⟩ := power_of_two hk h
  have s := toNat_log2 hn
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, hn, shr, if_neg (by omega), s, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem mul_power {k : Word} (hk : k ≠ 0) (h : and k (sub k 1) = 0) (a : Word) :
    mul k a = shl (sub 255 (clz k)) a := by
  obtain ⟨n, _, hn⟩ := power_of_two hk h
  have s := toNat_log2 hn
  apply BitVec.eq_of_toNat_eq
  rw [mul, BitVec.toNat_mul, hn, shl, if_neg (by omega), s, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mul_comm]

theorem power_div : Statements.power_div :=
  fun a _ h1 h => div_power (ne_zero_of_one_lt h1) h a

/-! ## Bounds of terms -/

theorem le_ones {a m : Word} (h : Ones a m) : a ≤ m := by
  rw [← h, BitVec.le_def, BitVec.toNat_and]; exact Nat.and_le_right
theorem ones_zero {a : Word} (h : Ones a 0) : a = 0 := h.symm.trans BitVec.and_zero

theorem bit_eq : Statements.bit_eq := by
  intro k a m h hk
  rw [eq, bool_eq_zero, beq_eq_false_iff_ne]
  rintro rfl
  apply hk
  rw [← h]; bitwise_goal
theorem bit_ltOnes : Statements.bit_ltOnes := by
  intro a k m h hk
  rw [lt, BitVec.ult_iff_lt.2 (Nat.lt_of_le_of_lt (le_ones h) hk)]; rfl
theorem bit_ltLow : Statements.bit_ltLow := by
  intro a k l h hk; apply lt_eq_zero
  exact Nat.not_lt.2 (Nat.le_trans hk h)
theorem bit_onesLt : Statements.bit_onesLt := by
  intro k a m h hk; apply lt_eq_zero
  exact Nat.not_lt.2 (Nat.le_trans (le_ones h) hk)
theorem bit_lowLt : Statements.bit_lowLt := by
  intro k a l h hk
  rw [lt, BitVec.ult_iff_lt.2 (Nat.lt_of_lt_of_le hk h)]; rfl
theorem bit_and : Statements.bit_and := by
  intro a b m n ha hb h
  have : and a b = and (and a b) (and m n) := by
    conv => lhs; rw [← ha, ← hb]
    bitwise_goal
  rw [this, h]; exact BitVec.and_zero
theorem bit_mask : Statements.bit_mask := by
  intro k a m h hk
  conv => lhs; rw [← h, ← hk]
  conv => rhs; rw [← h, ← hk]
  bitwise_goal
theorem bit_or : Statements.bit_or := by
  intro k a m h hk
  rw [← h, ← hk]; bitwise_goal

theorem shl_ones {a m : Word} (k : Word) (h : Ones a m) : Ones (shl k a) (shl k m) := by
  unfold shl Ones; split
  · rfl
  · rw [← BitVec.shiftLeft_and_distrib, h]
theorem shr_ones {a m : Word} (k : Word) (h : Ones a m) : Ones (shr k a) (shr k m) := by
  unfold shr Ones; split
  · rfl
  · rw [← BitVec.ushiftRight_and_distrib, h]
theorem bit_shl : Statements.bit_shl := fun k _ _ h z => ones_zero (z ▸ shl_ones k h)
theorem bit_shr : Statements.bit_shr := fun k _ _ h z => ones_zero (z ▸ shr_ones k h)

theorem ones_lit : Statements.ones_lit := fun _ => BitVec.and_self
theorem ones_and : Statements.ones_and := by
  intro a b m n ha hb
  rw [← ha, ← hb]; unfold Ones; bitwise_goal
theorem ones_or : Statements.ones_or := by
  intro a b m n ha hb
  rw [← ha, ← hb]; unfold Ones; bitwise_goal
theorem ones_xor : Statements.ones_xor := by
  intro a b m n ha hb
  rw [← ha, ← hb]; unfold Ones; bitwise_goal
theorem ones_shr : Statements.ones_shr := fun k _ _ h => shr_ones k h
theorem ones_shl : Statements.ones_shl := fun k _ _ h => shl_ones k h
theorem ones_bool (p : Bool) : Ones (bool p) 1 := by unfold Ones; cases p <;> decide
theorem ones_lt : Statements.ones_lt := fun _ _ => ones_bool _
theorem ones_gt : Statements.ones_gt := fun _ _ => ones_bool _
theorem ones_leq : Statements.ones_leq := fun _ _ => ones_bool _
theorem ones_geq : Statements.ones_geq := fun _ _ => ones_bool _
theorem ones_slt : Statements.ones_slt := fun _ _ => ones_bool _
theorem ones_sgt : Statements.ones_sgt := fun _ _ => ones_bool _
theorem ones_eq : Statements.ones_eq := fun _ _ => ones_bool _
theorem ones_iszero : Statements.ones_iszero := fun _ => ones_bool _

/-- A value below a power of two only has bits below it. -/
theorem ones_below {a m : Word} {n : Nat} (hm : m.toNat = 2 ^ n - 1) (h : a.toNat < 2 ^ n) : Ones a m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem ones_clz : Statements.ones_clz := by
  intro a
  apply ones_below (n := 9) rfl
  exact Nat.lt_of_le_of_lt (BitVec.le_def.1 BitVec.clz_le) (by decide)
theorem ones_ite : Statements.ones_ite := by
  intro c a b m n ha hb
  unfold ite; split
  · rw [← hb]; unfold Ones; bitwise_goal
  · rw [← ha]; unfold Ones; bitwise_goal

/-- All bits up to the highest one of `m`. -/
theorem fill {a m : Word} (h : a ≤ m) :
    Ones a (shr (clz m) 115792089237316195423570985008687907853269984665640564039457584007913129639935) := by
  have u := BitVec.toNat_lt_two_pow_sub_clz (x := m)
  have h : a.toNat ≤ m.toNat := h
  have c : (clz m).toNat ≤ 256 := BitVec.le_def.1 BitVec.clz_le
  apply ones_below (n := 256 - (clz m).toNat) _ (Nat.lt_of_le_of_lt h u)
  unfold shr; split
  · rw [show 256 - (clz m).toNat = 0 by omega]; rfl
  · rw [maxWord_eq, BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow]
    have e : 2 ^ 256 = 2 ^ (256 - (clz m).toNat) * 2 ^ (clz m).toNat := by
      rw [← Nat.pow_add, Nat.sub_add_cancel c]
    have p := Nat.two_pow_pos (clz m).toNat
    have q := Nat.two_pow_pos (256 - (clz m).toNat)
    rw [e]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul]; omega
    · rw [Nat.sub_add_cancel q]; omega

theorem le_fill {a m : Word} (h : Ones a m) :
    a ≤ shr (clz m) 115792089237316195423570985008687907853269984665640564039457584007913129639935 :=
  le_ones (fill (le_ones h))

theorem ones_min : Statements.ones_min := by
  intro a b m n ha hb
  apply fill
  have := (le_ones ha); have := (le_ones hb)
  unfold umin; split <;> split <;> bv_omega
theorem ones_max : Statements.ones_max := by
  intro a b m n ha hb
  apply fill
  have := (le_ones ha); have := (le_ones hb)
  unfold umax; split <;> split <;> bv_omega
theorem ones_add : Statements.ones_add := by
  intro a b m n ha hb h
  apply fill
  have x := (le_fill ha); have y := (le_fill hb)
  generalize shr (clz m) _ = m' at *
  generalize shr (clz n) _ = n' at *
  simp only [add, sub] at *; bv_omega
theorem ones_mulPower : Statements.ones_mulPower := by
  intro k a m h hk
  by_cases z : k = 0
  · subst z; unfold mul; rw [show ∀ x : Word, 0 * x = 0 from fun _ => BitVec.zero_mul]; exact BitVec.zero_and
  · obtain ⟨n, _, hn⟩ := power_of_two z hk
    have s : ∀ x : Word, mul k x = x <<< n := by
      intro x; apply BitVec.eq_of_toNat_eq
      rw [mul, BitVec.toNat_mul, hn, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [s, s]; unfold Ones; rw [← BitVec.shiftLeft_and_distrib, h]
theorem ones_zeroMul : Statements.ones_zeroMul := by
  intro a b m h z; subst z; rw [ones_zero h, show mul 0 b = 0 from BitVec.zero_mul]; rfl
theorem ones_mulZero : Statements.ones_mulZero := by
  intro a b m h z; subst z; rw [ones_zero h, show mul a 0 = 0 from BitVec.mul_zero]; rfl

theorem mul_le {a b m n : Word} (ha : a ≤ m) (hb : b ≤ n) (h : m.toNat * n.toNat < 2 ^ 256) :
    mul a b ≤ mul m n := by
  have p := Nat.mul_le_mul (BitVec.le_def.1 ha) (BitVec.le_def.1 hb)
  rw [BitVec.le_def, toNat_mul h, toNat_mul (Nat.lt_of_le_of_lt p h)]; exact p

theorem ones_mul : Statements.ones_mul := by
  intro a b m n ha hb h
  apply fill
  have x := le_fill ha; have y := le_fill hb
  generalize shr (clz m) _ = m' at *
  generalize shr (clz n) _ = n' at *
  rw [maxWord_eq] at h
  apply mul_le x y
  rw [Nat.mul_comm]
  exact Nat.lt_of_le_of_lt (fits_max_div h) (by decide)

theorem low_lit : Statements.low_lit := fun _ => BitVec.le_refl _
theorem low_sub : Statements.low_sub := by
  intro k a h ha hk; unfold Low High sub at *; bv_omega
theorem low_max : Statements.low_max := by
  intro a b m n ha hb
  unfold Low umax at *; split <;> split <;> bv_omega

theorem high_lit : Statements.high_lit := fun _ => BitVec.le_refl _
theorem high_and : Statements.high_and := by
  intro k a; unfold High
  rw [BitVec.le_def, and, BitVec.toNat_and]; exact Nat.and_le_left
theorem high_modZero : Statements.high_modZero := by
  intro a; unfold High; rw [Hevm.mod_zero]; exact BitVec.le_refl _
theorem high_mod : Statements.high_mod := by
  intro a k h
  have m := mod_lt a h
  unfold High sub; bv_omega
theorem high_div : Statements.high_div := by
  intro a k h ha
  unfold High; rw [BitVec.le_def, toNat_div, toNat_div]; exact Nat.div_le_div_right ha
theorem high_zeroMul : Statements.high_zeroMul := by
  intro a; unfold High; rw [show mul 0 a = 0 from BitVec.zero_mul]; exact BitVec.le_refl _
theorem high_mul : Statements.high_mul := by
  intro k a h ha _ hk
  rw [maxWord_eq] at hk
  exact mul_le (BitVec.le_refl _) ha (Nat.lt_of_le_of_lt (fits_max_div hk) (by decide))
theorem high_add : Statements.high_add := by
  intro k a h ha hk; unfold High add sub at *; bv_omega
theorem high_shr : Statements.high_shr := by
  intro k a h ha
  unfold High shr; split
  · exact BitVec.le_refl _
  · rw [BitVec.le_def, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right ha

theorem propBit_ltOnes : Statements.propBit_ltOnes := fun _ _ _ h g => iff_true_intro (Nat.lt_of_le_of_lt (le_ones h) g)
theorem propBit_onesLt : Statements.propBit_onesLt := fun _ _ _ h g => iff_false_intro (BitVec.not_lt.2 (BitVec.le_trans (le_ones h) g))
theorem propBit_leqOnes : Statements.propBit_leqOnes := fun _ _ _ h g => iff_true_intro (BitVec.le_trans (le_ones h) g)
theorem propBit_onesLeq : Statements.propBit_onesLeq := fun _ _ _ h g => iff_false_intro (BitVec.not_le.2 (Nat.lt_of_le_of_lt (le_ones h) g))
theorem propBit_ltLow : Statements.propBit_ltLow := fun _ _ _ h g => iff_false_intro (BitVec.not_lt.2 (BitVec.le_trans g h))
theorem propBit_lowLt : Statements.propBit_lowLt := fun _ _ _ h g => iff_true_intro (Nat.lt_of_lt_of_le g h)
theorem propBit_leqLow : Statements.propBit_leqLow := fun _ _ _ h g => iff_false_intro (BitVec.not_le.2 (Nat.lt_of_lt_of_le g h))
theorem propBit_lowLeq : Statements.propBit_lowLeq := fun _ _ _ h g => iff_true_intro (BitVec.le_trans g h)
theorem propBit_eq : Statements.propBit_eq := by
  intro k a m h hk
  refine iff_false_intro fun e => ?_
  have := bit_eq k a m h hk
  rw [eq, bool_eq_zero, beq_eq_false_iff_ne] at this
  exact this e


theorem structure_add : Statements.structure_add := by
  intro a b m n ha hb h; unfold High add sub at *; bv_omega
theorem structure_mulZero : Statements.structure_mulZero := by
  intro a b n hb z; subst z
  rw [show b = 0 from BitVec.eq_of_toNat_eq (Nat.le_zero.1 hb), show mul a 0 = 0 from BitVec.mul_zero]
  exact BitVec.le_refl _
theorem structure_mul : Statements.structure_mul := by
  intro a b m n ha hb h
  rw [maxWord_eq] at h
  apply mul_le ha hb
  rw [Nat.mul_comm]
  exact Nat.lt_of_le_of_lt (fits_max_div h) (by decide)
theorem structure_divLit : Statements.structure_divLit := high_div
theorem structure_div : Statements.structure_div := by
  intro a b h ha
  unfold High; rw [BitVec.le_def, toNat_div]; exact Nat.le_trans (Nat.div_le_self _ _) ha
theorem structure_mod : Statements.structure_mod :=
  fun a b _ ha => Nat.le_trans (mod_le a b) ha
theorem structure_modLit : Statements.structure_modLit := by
  intro a k h ha hk
  have x := high_mod a k hk
  have y := structure_mod a k h ha
  unfold High umin at *; split <;> assumption
theorem structure_min : Statements.structure_min := by
  intro a b m n ha hb
  unfold High umin at *; split <;> split <;> bv_omega
theorem structure_max : Statements.structure_max := by
  intro a b m n ha hb
  unfold High umax at *; split <;> split <;> bv_omega
theorem structure_ite : Statements.structure_ite := by
  intro c a b m n ha hb
  unfold High ite umax at *; split <;> split <;> bv_omega

/-! ## Rewriting under a mask -/

theorem shl_bit (k a : Word) (i : Nat) :
    (shl k a).getLsbD i = (decide (i < 256) && !decide (i < k.toNat) && a.getLsbD (i - k.toNat)) := by
  unfold shl; split
  · rw [show BitVec.getLsbD (0 : Word) i = false from BitVec.getLsbD_zero]; grind
  · rw [BitVec.getLsbD_shiftLeft]
theorem shr_bit (k a : Word) (i : Nat) : (shr k a).getLsbD i = a.getLsbD (k.toNat + i) := by
  unfold shr; split
  · rw [show BitVec.getLsbD (0 : Word) i = false from BitVec.getLsbD_zero]
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
  · rw [BitVec.getLsbD_ushiftRight]

theorem bits {a b : Word} (h : a = b) (i : Nat) : a.getLsbD i = b.getLsbD i := h ▸ rfl

/-- Reduces an equation to one on the bits. -/
macro "by_bits" i:ident : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro $i $(Lean.mkIdent `hi)
  simp only [and, or, BitVec.getLsbD_and, BitVec.getLsbD_or, shl_bit, shr_bit, getLsbD_max, getLsbD_max'] ))
macro "to_bits" h:ident : tactic => `(tactic|
  simp only [and, or, BitVec.getLsbD_and, BitVec.getLsbD_or, shl_bit, shr_bit, getLsbD_max, getLsbD_max',
    show ∀ j, BitVec.getLsbD (0 : Word) j = false from fun _ => BitVec.getLsbD_zero] at $h:ident)

theorem hidden_or : Statements.hidden_or := by
  intro m a b c d ha hb
  by_bits i
  have x := bits ha i; have y := bits hb i
  to_bits x; to_bits y; grind
theorem hidden_orL : Statements.hidden_orL := by
  intro m a b n d ha hz hb
  by_bits i
  have x := bits ha i; have y := bits hb i; have z := bits hz i
  to_bits x; to_bits y; to_bits z; grind
theorem hidden_orR : Statements.hidden_orR := by
  intro m a b n c hb hz ha
  by_bits i
  have x := bits ha i; have y := bits hb i; have z := bits hz i
  to_bits x; to_bits y; to_bits z; grind
theorem hidden_and : Statements.hidden_and := by
  intro m k a c h
  by_bits i
  have x := bits h i
  to_bits x; grind
theorem hidden_shl' (m k a c : Word) (h : and (shr k m) a = and (shr k m) c) :
    and m (shl k a) = and m (shl k c) := by
  by_bits i
  have x := bits h (i - k.toNat)
  to_bits x; grind
theorem hidden_shl : Statements.hidden_shl := fun m k a c _ h => hidden_shl' m k a c h
theorem hidden_shr : Statements.hidden_shr := by
  intro m k a c _ h
  by_bits i
  have x := bits h (k.toNat + i)
  have out : ¬ k.toNat + i < 256 → a.getLsbD (k.toNat + i) = false ∧ c.getLsbD (k.toNat + i) = false :=
    fun g => ⟨BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)⟩
  to_bits x; grind
theorem hidden_mul : Statements.hidden_mul := by
  intro m k a c hk p h
  rw [div_power hk p] at h
  rw [mul_power hk p, mul_power hk p]
  exact hidden_shl' _ _ _ _ h
theorem hidden_same : Statements.hidden_same := fun _ _ => rfl

theorem field_lit : Statements.field_lit := fun _ _ _ => rfl
theorem field_or : Statements.field_or := by
  intro m k a b c d ha hb; subst ha; subst hb
  by_bits i; grind
theorem field_and : Statements.field_and := by
  intro m k l a c h; subst h
  by_bits i; grind
theorem field_andZero : Statements.field_andZero := by
  intro m k l a h
  rw [field_and m k l a _ rfl, h]; exact BitVec.zero_and
theorem field_shlZero : Statements.field_shlZero := by
  intro m k l a h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have x := bits h i
  to_bits x
  rw [show BitVec.getLsbD (0 : Word) i = false from BitVec.getLsbD_zero]
  simp only [and, BitVec.getLsbD_and, shl_bit, shr_bit]
  grind
theorem field_shl : Statements.field_shl := by
  intro m k l a c hl fits h; subst h
  have s : (sub k l).toNat = k.toNat - l.toNat := toNat_sub hl
  have hl : l.toNat ≤ k.toNat := hl
  by_bits i
  have x := bits fits i
  to_bits x
  rw [s, show k.toNat - l.toNat + i = k.toNat + i - l.toNat by omega]; grind
theorem field_mulZero : Statements.field_mulZero := by
  intro m k l a hl p h
  rw [mul_power hl p] at *
  exact field_shlZero _ _ _ _ h
theorem field_mul : Statements.field_mul := by
  intro m k l a c hl p g fits h
  rw [mul_power hl p]
  exact field_shl _ _ _ _ _ g fits h
theorem field_here : Statements.field_here := by
  intro m k a h; subst h
  rw [show shr 0 a = a from shift_shrBy0 a]

theorem masked_fieldDiv : Statements.masked_fieldDiv := by
  intro m a l c hl p h
  rw [div_power hl p]; exact h
theorem masked_fieldShr : Statements.masked_fieldShr := fun _ _ _ _ h => h
theorem masked_hiddenAnd : Statements.masked_hiddenAnd := fun _ _ _ h => h

theorem max_and (a : Word) :
    and 115792089237316195423570985008687907853269984665640564039457584007913129639935 a = a :=
  andOr_maxAnd a

theorem masked_hiddenShr : Statements.masked_hiddenShr := by
  intro k a c hk h
  have := hidden_shr _ k a c hk h
  rwa [max_and, max_and] at this
theorem masked_hiddenShl : Statements.masked_hiddenShl := by
  intro k a c _ h
  have := hidden_shl' _ k a c h
  rwa [max_and, max_and] at this

/-! ## Intervals -/

theorem interval_lit : Statements.interval_lit := by
  intro k; unfold Within; split <;> bv_omega
theorem interval_mod : Statements.interval_mod := by
  intro a k h
  have x := high_mod a k h
  unfold High at x; unfold Within; split <;> bv_omega
theorem interval_add : Statements.interval_add := by
  intro k a f t h
  unfold Within add at *; split at h <;> split <;> bv_omega
theorem interval_subFrom : Statements.interval_subFrom := by
  intro k a f t h
  unfold Within sub at *; split at h <;> split <;> bv_omega
theorem interval_sub : Statements.interval_sub := by
  intro a k f t h
  unfold Within sub at *; split at h <;> split <;> bv_omega

theorem toNat_half {k : Word} (h : k < 31) :
    (shl (add (mul 8 k) 7) 1).toNat = 2 ^ (k.toNat * 8 + 7) := by
  have h : k.toNat < 31 := h
  have e : (add (mul 8 k) 7).toNat = k.toNat * 8 + 7 := by unfold add mul; bv_omega
  rw [shl, if_neg (by omega), e, BitVec.toNat_shiftLeft, show BitVec.toNat (1 : Word) = 1 from rfl,
    Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem half_le {k : Word} (h : k < 31) : 2 ^ (k.toNat * 8 + 7) ≤ 2 ^ 247 :=
  Nat.pow_le_pow_right (by decide) (by have : k.toNat < 31 := h; omega)

theorem high_bits {a : Word} {n i : Nat} (h : a.toNat < 2 ^ n) (g : n ≤ i) : a.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) g))

/-- Sign extension keeps a value whose bits from `k * 8 + 7` on are equal. -/
theorem sex_small {k : Word} (h : k < 31) {a : Word}
    (s : a.toNat < 2 ^ (k.toNat * 8 + 7) ∨ 2 ^ 256 - 2 ^ (k.toNat * 8 + 7) ≤ a.toNat) : sex k a = a := by
  have h : k.toNat < 31 := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sex_bit (by omega) _ hi]
  by_cases g : i < k.toNat * 8 + 7
  · rw [Nat.min_eq_left (by omega)]
  rw [Nat.min_eq_right (by omega)]
  cases s with
  | inl s => rw [high_bits s (by omega), high_bits s (by omega)]
  | inr s =>
    have s : (~~~a).toNat < 2 ^ (k.toNat * 8 + 7) := by
      have := a.isLt
      rw [BitVec.toNat_not]; omega
    have x := high_bits s (Nat.le_refl _)
    have y := high_bits s (i := i) (by omega)
    rw [BitVec.getLsbD_not] at x y
    have : k.toNat * 8 + 7 < 256 := by omega
    simp_all

theorem sex_range {k : Word} (h : k < 31) (a : Word) :
    (sex k a).toNat < 2 ^ (k.toNat * 8 + 7) ∨ 2 ^ 256 - 2 ^ (k.toNat * 8 + 7) ≤ (sex k a).toNat := by
  have kl : k.toNat < 31 := h
  have le := half_le h
  have e : sex k a = (a.setWidth (k.toNat * 8 + 8)).signExtend 256 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [sex_bit (by omega) _ hi, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    grind
  have e := congrArg BitVec.toInt e
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond] at e
  have u := BitVec.two_mul_toInt_lt (x := a.setWidth (k.toNat * 8 + 8))
  have l := BitVec.le_two_mul_toInt (x := a.setWidth (k.toNat * 8 + 8))
  have p : (2 : Int) ^ (k.toNat * 8 + 8) = 2 * ((2 ^ (k.toNat * 8 + 7) : Nat) : Int) := by
    rw [Int.pow_succ, Int.mul_comm]; simp
  rw [p] at u l
  have := (sex k a).isLt
  split at e <;> omega

theorem interval_sex : Statements.interval_sex := by
  intro k a h
  have hh := toNat_half h
  have le := half_le h
  have pos : 0 < 2 ^ (k.toNat * 8 + 7) := Nat.pow_pos (by decide)
  have r := sex_range h a
  rw [← hh] at le r pos
  generalize shl (add (mul 8 k) 7) 1 = half at *
  generalize sex k a = x at *
  unfold Within sub; split <;> bv_omega
theorem interval_sexKeep : Statements.interval_sexKeep := by
  intro k a f t w h h1 h2
  have hh := toNat_half h
  have le := half_le h
  have pos : 0 < 2 ^ (k.toNat * 8 + 7) := Nat.pow_pos (by decide)
  rw [sex_small h (a := a)]
  · exact w
  rw [← hh] at le pos ⊢
  generalize shl (add (mul 8 k) 7) 1 = half at *
  unfold Within add sub mul at *; split at w <;> bv_omega

theorem meet_empty : Statements.meet_empty := by
  intro a h l ha la x; unfold High Low at *; bv_omega
theorem meet_apart : Statements.meet_apart := by
  intro a f t h l w ha la o x; unfold High Low Within umin umax at *; grind
theorem meet_both : Statements.meet_both := by
  intro a f t l h w la ha o; unfold High Low Within umin umax at *; grind
theorem meet_gapAbove : Statements.meet_gapAbove := by
  intro a h f t l ha w la o x; unfold High Low Within umin at *; grind
theorem meet_lowerPart : Statements.meet_lowerPart := by
  intro a h f t l ha w la o; unfold High Low Within umin at *; grind
theorem meet_gapBelow : Statements.meet_gapBelow := by
  intro a f t l h w la ha o x; unfold High Low Within umax at *; grind
theorem meet_upperPart : Statements.meet_upperPart := by
  intro a f t l h w la ha o; unfold High Low Within umax at *; grind
theorem meet_twoParts : Statements.meet_twoParts := fun _ _ _ l h => ⟨l, h⟩

theorem moved_add : Statements.moved_add := by
  intro k a l h hl hh
  unfold High Low Within add sub at *; split <;> bv_omega
theorem moved_sub : Statements.moved_sub := by
  intro k a h l hh hl
  unfold High Low Within sub at *; split <;> bv_omega
theorem moved_not : Statements.moved_not := by
  intro a h l hh hl
  unfold High Low Within not at *; split <;> bv_omega

theorem fact_eqLit : Statements.fact_eqLit := by
  intro k a h; subst h; exact interval_lit k
theorem fact_litEq : Statements.fact_litEq := by
  intro a k h; subst h; exact interval_lit a
theorem fact_atMost : Statements.fact_atMost := by
  intro a k h; unfold Within; split <;> bv_omega
theorem fact_below : Statements.fact_below := by
  intro a k h hk; unfold Within sub; split <;> bv_omega
theorem fact_atLeast : Statements.fact_atLeast := by
  intro k a h; unfold Within; split <;> bv_omega
theorem fact_above : Statements.fact_above := by
  intro k a h hk; unfold Within add; split <;> bv_omega
theorem chain_le : Statements.chain_le := by
  intro a b h ab hb; unfold High at hb; unfold Within; split <;> bv_omega
theorem chain_lt : Statements.chain_lt := by
  intro a b h ab hb hk; unfold High at hb; unfold Within sub; split <;> bv_omega

/-! ## Rewrites that use bounds -/

theorem scale_div : Statements.scale_div := by
  intro k a l m n ha hm hk hl fit
  have fit := Nat.le_trans (Nat.mul_le_mul_left k.toNat (BitVec.le_def.1 ha)) (fits_max_div fit)
  have m0 := ne_zero_of_one_lt hm
  have mp := pos_of_ne_zero m0
  have hk := congrArg BitVec.toNat hk
  have hl := congrArg BitVec.toNat hl
  rw [toNat_mod m0] at hk hl
  obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero hk
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero hl
  have dx : (div k m).toNat = x := by rw [toNat_div, hx, Nat.mul_div_cancel_left _ mp]
  have dy : (div l m).toNat = y := by rw [toNat_div, hy, Nat.mul_div_cancel_left _ mp]
  have fit' : x * a.toNat < 2 ^ 256 := by
    have : x * a.toNat ≤ k.toNat * a.toNat :=
      Nat.mul_le_mul_right _ (by rw [hx]; exact Nat.le_mul_of_pos_left _ mp)
    omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_div, toNat_mul (by omega), toNat_mul (by rw [dx]; exact fit'), dx, dy, hx, hy,
    Nat.mul_assoc, Nat.mul_div_mul_left _ _ mp]

theorem propOdd_mul : Statements.propOdd_mul := by
  intro k l a m h
  unfold mul at *
  constructor
  · intro e; rw [e, BitVec.mul_comm l a, BitVec.mul_assoc, h]; exact BitVec.mul_one _
  · intro e; rw [← e, BitVec.mul_comm k m, ← BitVec.mul_assoc, h]; exact (BitVec.one_mul _).symm
theorem odd_mul : Statements.odd_mul := by
  intro k l a m h
  apply bool_congr; simp only [beq_iff_eq]; exact propOdd_mul k l a m h

theorem knownMask_zero : Statements.knownMask_zero := by
  intro k a n ha h
  have f := fill ha
  generalize shr (clz n) _ = r at *
  unfold Ones and at *
  rw [← f, BitVec.and_comm a r, ← BitVec.and_assoc, h]; exact BitVec.zero_and
theorem knownMask_keep : Statements.knownMask_keep := by
  intro k a n ha h
  have f := fill ha
  generalize shr (clz n) _ = r at *
  unfold Ones and not at *
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have x := bits f i; have y := bits h i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    show BitVec.getLsbD (0 : Word) i = false from BitVec.getLsbD_zero] at *
  grind

theorem knownCompare_above : Statements.knownCompare_above :=
  fun _ _ _ ha h => lt_eq_zero (Nat.not_lt.2 (Nat.le_trans ha h))
theorem knownCompare_below : Statements.knownCompare_below := by
  intro a k n ha h
  have : a < k := Nat.lt_of_le_of_lt ha h
  rw [lt, BitVec.ult_iff_lt.2 this]; rfl

theorem mul_div_cancel {a b m n : Word} (ha : High a m) (hb : High b n)
    (h : m ≤ div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 n))
    (z : 0 ≠ b) : div (mul a b) b = a := by
  have u : n.toNat ≤ (umax 1 n).toNat := by unfold umax; split <;> bv_omega
  have f := fits_max_div h
  have p := Nat.mul_le_mul (Nat.le_trans (BitVec.le_def.1 hb) u) (BitVec.le_def.1 ha)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_mul (by rw [Nat.mul_comm]; omega), Nat.mul_div_cancel _ (pos_of_ne_zero (Ne.symm z))]

theorem guard_true {a b m n : Word} (ha : High a m) (hb : High b n)
    (h : m ≤ div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 n)) :
    0 = b ∨ div (mul a b) b = a :=
  (Decidable.em (0 = b)).imp id (mul_div_cancel ha hb h)

theorem check_iff {a b m n : Word} (ha : High a m) (hb : High b n)
    (h : m ≤ div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 n)) :
    div (mul a b) b = a ↔ ¬ 0 = b ∨ 0 = a := by
  by_cases z : 0 = b
  · subst z; rw [show div (mul a 0) 0 = 0 from if_pos rfl]; simp
  · exact iff_of_true (mul_div_cancel ha hb h z) (.inl z)

theorem knownMul_guard1 : Statements.knownMul_guard1 := by
  intro a b m n ha hb h; exact iff_true_intro ((guard_true ha hb h).symm.imp (fun x => x.symm) id)
theorem knownMul_guardSwap1 : Statements.knownMul_guardSwap1 := by
  intro b a m n ha hb h; exact iff_true_intro ((guard_true ha hb h).imp id (fun x => x.symm))
theorem knownMul_check1 : Statements.knownMul_check1 := by
  intro a b m n ha hb h; exact eq_comm.trans (check_iff ha hb h)
theorem knownMul_guard2 : Statements.knownMul_guard2 := by
  intro a b m n ha hb h; rw [mul_comm b a]; exact iff_true_intro ((guard_true ha hb h).symm.imp (fun x => x.symm) id)
theorem knownMul_guardSwap2 : Statements.knownMul_guardSwap2 := by
  intro b a m n ha hb h; rw [mul_comm b a]; exact iff_true_intro ((guard_true ha hb h).imp id (fun x => x.symm))
theorem knownMul_check2 : Statements.knownMul_check2 := by
  intro a b m n ha hb h; rw [mul_comm b a]; exact eq_comm.trans (check_iff ha hb h)
theorem knownMul_guard3 : Statements.knownMul_guard3 := by
  intro a b m n ha hb h; exact iff_true_intro ((guard_true ha hb h).symm.imp (fun x => x) id)
theorem knownMul_guardSwap3 : Statements.knownMul_guardSwap3 := by
  intro b a m n ha hb h; exact iff_true_intro ((guard_true ha hb h).imp id (fun x => x))
theorem knownMul_check3 : Statements.knownMul_check3 := by
  intro a b m n ha hb h; exact check_iff ha hb h
theorem knownMul_guard4 : Statements.knownMul_guard4 := by
  intro b a m n ha hb h; rw [mul_comm b a]; exact iff_true_intro ((guard_true ha hb h).symm.imp (fun x => x) id)
theorem knownMul_guardSwap4 : Statements.knownMul_guardSwap4 := by
  intro b a m n ha hb h; rw [mul_comm b a]; exact iff_true_intro ((guard_true ha hb h).imp id (fun x => x))
theorem knownMul_check4 : Statements.knownMul_check4 := by
  intro b a m n ha hb h; rw [mul_comm b a]; exact check_iff ha hb h

end Hevm.Rules

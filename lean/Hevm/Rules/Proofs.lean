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
macro "bitwise" : tactic => `(tactic| (
  intro _
  intros
  simp only [and, or, xor, not]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not,
    getElem_max, getElem_max', BitVec.getElem_zero, BitVec.ofNat_eq_ofNat]
  try grind ))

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

end Hevm.Rules

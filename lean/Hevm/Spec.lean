import EvmSemantics.Data.UInt256
import Hevm.Word

/-! `Hevm.Word` agrees with the reference semantics, operation by operation. -/

namespace Hevm
open EvmSemantics (UInt256)

def ofSpec (a : UInt256) : Word := BitVec.ofFin a.val

theorem toNat_ofSpec (a : UInt256) : (ofSpec a).toNat = a.toNat := rfl

theorem ofSpec_injective {a b : UInt256} (h : ofSpec a = ofSpec b) : a = b := by
  cases a; cases b; exact congrArg _ (congrArg BitVec.toFin h)

theorem toNat_ofNat (n : Nat) : (UInt256.ofNat n).toNat = n % 2 ^ 256 := rfl

theorem ofSpec_ofNat (n : Nat) : ofSpec (UInt256.ofNat n) = BitVec.ofNat 256 n := rfl

theorem ofSpec_eq_zero (a : UInt256) : ofSpec a = 0 ↔ a.toNat = 0 := by
  rw [← BitVec.toNat_inj]; rfl

theorem ofSpec_bool (p : Prop) [Decidable p] (b : Bool) (h : b = true ↔ p) :
    ofSpec (if p then UInt256.ofNat 1 else UInt256.ofNat 0) = bool b := by
  cases b <;> simp_all [bool] <;> rfl

theorem spec_add (a b : UInt256) : ofSpec (a.add b) = add (ofSpec a) (ofSpec b) := rfl
theorem spec_sub (a b : UInt256) : ofSpec (a.sub b) = sub (ofSpec a) (ofSpec b) := rfl
theorem spec_mul (a b : UInt256) : ofSpec (a.mul b) = mul (ofSpec a) (ofSpec b) := rfl

theorem spec_div (a b : UInt256) : ofSpec (a.div b) = div (ofSpec a) (ofSpec b) := by
  unfold div UInt256.div
  simp only [ofSpec_eq_zero, UInt256.toNat]; split <;> rfl

theorem spec_mod (a b : UInt256) : ofSpec (a.mod b) = mod (ofSpec a) (ofSpec b) := by
  unfold mod UInt256.mod
  simp only [ofSpec_eq_zero, UInt256.toNat]; split <;> rfl

theorem spec_addmod (a b n : UInt256) :
    ofSpec (a.addMod b n) = addmod (ofSpec a) (ofSpec b) (ofSpec n) := by
  unfold addmod UInt256.addMod
  simp only [ofSpec_eq_zero, UInt256.toNat]; split <;> rfl

theorem spec_mulmod (a b n : UInt256) :
    ofSpec (a.mulMod b n) = mulmod (ofSpec a) (ofSpec b) (ofSpec n) := by
  unfold mulmod UInt256.mulMod
  simp only [ofSpec_eq_zero, UInt256.toNat]; split <;> rfl

theorem spec_exp (a b : UInt256) : ofSpec (a.exp b) = exp (ofSpec a) (ofSpec b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UInt256.exp, exp, toNat_ofSpec, toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod _ _

theorem spec_and (a b : UInt256) : ofSpec (a.land b) = and (ofSpec a) (ofSpec b) := by
  apply BitVec.eq_of_toNat_eq
  rw [and, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ b.val.isLt)

theorem spec_or (a b : UInt256) : ofSpec (a.lor b) = or (ofSpec a) (ofSpec b) := by
  apply BitVec.eq_of_toNat_eq
  rw [or, BitVec.toNat_or]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.val.isLt b.val.isLt)

theorem spec_xor (a b : UInt256) : ofSpec (a.xor b) = xor (ofSpec a) (ofSpec b) := by
  apply BitVec.eq_of_toNat_eq
  rw [xor, BitVec.toNat_xor]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.val.isLt b.val.isLt)

theorem spec_not (a : UInt256) : ofSpec a.lnot = not (ofSpec a) := by
  apply BitVec.eq_of_toNat_eq
  rw [not, BitVec.toNat_not, UInt256.lnot, toNat_ofSpec, toNat_ofSpec, toNat_ofNat, UInt256.size]
  omega

theorem spec_lt (a b : UInt256) : ofSpec (a.lt b) = lt (ofSpec a) (ofSpec b) :=
  ofSpec_bool _ _ (by rw [BitVec.ult, decide_eq_true_iff]; rfl)

theorem spec_gt (a b : UInt256) : ofSpec (a.gt b) = gt (ofSpec a) (ofSpec b) :=
  ofSpec_bool _ _ (by rw [BitVec.ult, decide_eq_true_iff]; rfl)

theorem spec_eq (a b : UInt256) : ofSpec (a.eq b) = eq (ofSpec a) (ofSpec b) :=
  ofSpec_bool _ _ (by rw [beq_iff_eq, ← BitVec.toNat_inj]; rfl)

theorem spec_iszero (a : UInt256) : ofSpec a.isZero = iszero (ofSpec a) :=
  ofSpec_bool _ _ (by rw [beq_iff_eq, ofSpec_eq_zero])

theorem toInt_ofSpec (a : UInt256) : (ofSpec a).toInt = a.toSignedNat := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_ofSpec]
  unfold UInt256.toSignedNat UInt256.size
  have := a.val.isLt
  dsimp only
  split <;> split <;> first | rfl | omega

theorem spec_slt (a b : UInt256) : ofSpec (a.slt b) = slt (ofSpec a) (ofSpec b) :=
  ofSpec_bool _ _ (by simp [BitVec.slt, toInt_ofSpec])

theorem spec_sgt (a b : UInt256) : ofSpec (a.sgt b) = sgt (ofSpec a) (ofSpec b) :=
  ofSpec_bool _ _ (by simp [BitVec.slt, toInt_ofSpec])

theorem ofSpec_ofSignedInt (z : Int) : ofSpec (UInt256.ofSignedInt z) = BitVec.ofInt 256 z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, toNat_ofSpec, UInt256.ofSignedInt, toNat_ofNat, UInt256.size]
  omega

theorem spec_sdiv (a b : UInt256) : ofSpec (a.sdiv b) = sdiv (ofSpec a) (ofSpec b) := by
  unfold sdiv UInt256.sdiv
  simp only [ofSpec_eq_zero]
  split
  · rfl
  · rw [ofSpec_ofSignedInt, ← toInt_ofSpec, ← toInt_ofSpec]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]

theorem spec_smod (a b : UInt256) : ofSpec (a.smod b) = smod (ofSpec a) (ofSpec b) := by
  unfold smod UInt256.smod
  simp only [ofSpec_eq_zero]
  split
  · rfl
  · rw [ofSpec_ofSignedInt, ← toInt_ofSpec, ← toInt_ofSpec, ← BitVec.toInt_srem, BitVec.ofInt_toInt]

theorem spec_shl (a s : UInt256) : ofSpec (a.shiftLeft s) = shl (ofSpec s) (ofSpec a) := by
  unfold shl UInt256.shiftLeft
  by_cases h : 256 ≤ s.toNat
  · rw [if_pos (show 256 ≤ (ofSpec s).toNat from h), if_pos h]; rfl
  · rw [if_neg (show ¬ 256 ≤ (ofSpec s).toNat from h), if_neg h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    exact Nat.mod_mod _ _

theorem spec_shr (a s : UInt256) : ofSpec (a.shiftRight s) = shr (ofSpec s) (ofSpec a) := by
  unfold shr UInt256.shiftRight
  by_cases h : 256 ≤ s.toNat
  · rw [if_pos (show 256 ≤ (ofSpec s).toNat from h), if_pos h]; rfl
  · rw [if_neg (show ¬ 256 ≤ (ofSpec s).toNat from h), if_neg h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight]
    exact Fin.shiftRight_val _ _

theorem spec_sar (a s : UInt256) : ofSpec (a.sar s) = sar (ofSpec s) (ofSpec a) := by
  have hn : a.toSignedNat < 0 ↔ (ofSpec a).msb = true := by
    rw [← toInt_ofSpec, BitVec.msb_eq_toInt]; simp
  have lo : -2 ^ 255 ≤ (ofSpec a).toInt := BitVec.le_toInt (ofSpec a)
  have hi : (ofSpec a).toInt < 2 ^ 255 := BitVec.toInt_lt (x := ofSpec a)
  unfold sar UInt256.sar
  by_cases g : 255 ≤ s.toNat
  · rw [if_pos (show 255 ≤ (ofSpec s).toNat from g)]
    have quot (h : ¬ s.toNat ≥ 256) : (2 ^ s.toNat : Int) = 2 ^ 255 := by
      rw [show s.toNat = 255 by omega]
    by_cases m : a.toSignedNat < 0
    · rw [if_pos (hn.1 m), if_pos m]
      split
      · rw [ofSpec_ofSignedInt]; decide
      · next h =>
        rw [← toInt_ofSpec] at m
        dsimp only
        rw [ofSpec_ofSignedInt, ← toInt_ofSpec, quot h,
          show (ofSpec a).toInt / (2 ^ 255 : Int) = -1 by omega]
        decide
    · rw [if_neg (fun k => m (hn.2 k)), if_neg m]
      split
      · rfl
      · next h =>
        rw [← toInt_ofSpec] at m
        dsimp only
        rw [ofSpec_ofSignedInt, ← toInt_ofSpec, quot h,
          show (ofSpec a).toInt / (2 ^ 255 : Int) = 0 by omega]
        rfl
  · rw [if_neg (show ¬ 255 ≤ (ofSpec s).toNat from g), if_neg (show ¬ s.toNat ≥ 256 by omega)]
    dsimp only
    rw [ofSpec_ofSignedInt, ← toInt_ofSpec]
    apply BitVec.eq_of_toInt_eq
    have e : ((ofSpec a).sshiftRight s.toNat).toInt = (ofSpec a).toInt / 2 ^ s.toNat := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast
    show _ = ((ofSpec a).sshiftRight s.toNat).toInt
    rw [← e, BitVec.ofInt_toInt]

theorem spec_clz (a : UInt256) : ofSpec a.clz = clz (ofSpec a) := by
  unfold clz UInt256.clz
  by_cases h : a.toNat = 0
  · rw [if_pos h, BitVec.clz_eq_iff_eq_zero.2 ((ofSpec_eq_zero a).2 h)]; rfl
  · have nz : ofSpec a ≠ 0#256 := fun k => h ((ofSpec_eq_zero a).1 k)
    have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) nz
    have hi := BitVec.toNat_lt_two_pow_sub_clz (x := ofSpec a)
    have c : (ofSpec a).clz.toNat < 256 := BitVec.lt_def.1 (BitVec.clz_lt_iff_ne_zero.2 nz)
    rw [toNat_ofSpec] at lo hi
    have l1 := (Nat.le_log2 h).2 lo
    have l2 := (Nat.log2_lt h).2 hi
    rw [if_neg h, ofSpec_ofNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega

theorem sex_bit (b x : Word) (i : Nat) (h : b.toNat < 32) (hi : i < 256) :
    (sex b x).getLsbD i = x.getLsbD (min i (b.toNat * 8 + 7)) := by
  have low : (BitVec.allOnes 256 >>> (256 - (b.toNat * 8 + 7))).getLsbD i
      = decide (i < b.toNat * 8 + 7) := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    exact decide_eq_decide.2 (by omega)
  unfold sex
  rw [if_neg (by omega)]
  dsimp only
  by_cases l : i < b.toNat * 8 + 7
  · rw [Nat.min_eq_left (by omega)]
    split <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, low, l, hi] <;>
      simp
  · rw [Nat.min_eq_right (by omega)]
    split <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, low, l, hi] <;>
      simp_all

theorem spec_sex (b x : UInt256) : ofSpec (b.signExtend x) = sex (ofSpec b) (ofSpec x) := by
  by_cases g : 32 ≤ b.toNat
  · unfold sex UInt256.signExtend
    rw [if_pos (show b.toNat ≥ 31 by omega), if_pos (show 32 ≤ (ofSpec b).toNat from g)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sex_bit _ _ _ (by rw [toNat_ofSpec]; omega) hi, toNat_ofSpec]
  unfold UInt256.signExtend
  by_cases h : 31 ≤ b.toNat
  · rw [if_pos h, Nat.min_eq_left (by omega)]
  · rw [if_neg h]
    have bit (n : Nat) (k : Nat) (hk : k < 256) :
        (ofSpec (UInt256.ofNat n)).getLsbD k = n.testBit k := by
      rw [ofSpec_ofNat, BitVec.getLsbD_ofNat]; simp [hk]
    have xb (k : Nat) : (ofSpec x).getLsbD k = x.toNat.testBit k := rfl
    have sign : (x.toNat >>> (8 * b.toNat + 7) &&& 1 = 1) ↔
        x.toNat.testBit (b.toNat * 8 + 7) = true := by
      rw [Nat.testBit, Nat.mul_comm, Nat.and_comm]
      have := Nat.one_and_eq_mod_two (x.toNat >>> (b.toNat * 8 + 7))
      rw [this]; simp
    simp only [decide_eq_true_iff, sign, xb]
    have m1 : UInt256.size - 1 = 2 ^ 256 - 1 := rfl
    rw [Nat.one_shiftLeft, m1]
    split <;> rw [bit _ _ hi] <;>
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] <;>
      by_cases l : i < b.toNat * 8 + 7
    · rw [Nat.min_eq_left (by omega)]
      simp [show i < (8 * b.toNat + 7).succ by omega, hi]
    · next s =>
      rw [Nat.min_eq_right (by omega), s]
      by_cases e : i = b.toNat * 8 + 7
      · subst e; simp [s]
      · simp [show ¬ i < (8 * b.toNat + 7).succ by omega, hi]
    · rw [Nat.min_eq_left (by omega)]
      simp [show i < (8 * b.toNat + 7).succ by omega]
    · next s =>
      rw [Nat.min_eq_right (by omega)]
      by_cases e : i = b.toNat * 8 + 7
      · subst e; simp [s]
      · simp [show ¬ i < (8 * b.toNat + 7).succ by omega, s]

end Hevm

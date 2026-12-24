import Hevm.Arith
import Hevm.AbstractLemmas.Statements

namespace Hevm.AbstractLemmas

theorem comm : Statements.comm := mul_comm

theorem identity1 : Statements.identity1 := by
  intro a b h; subst h; exact BitVec.zero_mul
theorem identity2 : Statements.identity2 := by
  intro a b h; subst h; exact BitVec.mul_zero
theorem identity3 : Statements.identity3 := by
  intro a b h; subst h; exact BitVec.one_mul b
theorem identity4 : Statements.identity4 := by
  intro a b h; subst h; exact BitVec.mul_one a

theorem quot_fits (a b : Word) : (div a b).toNat * b.toNat ≤ a.toNat := by
  rw [toNat_div]; exact Nat.div_mul_le_self _ _

theorem toNat_quot_mul (a b : Word) : (mul (div a b) b).toNat = (div a b).toNat * b.toNat :=
  toNat_mul (Nat.lt_of_le_of_lt (quot_fits a b) a.isLt)

theorem divMulLink : Statements.divMulLink := by
  intro a b
  show (mul (div a b) b).toNat ≤ a.toNat
  rw [toNat_quot_mul]; exact quot_fits a b

theorem mulMono : Statements.mulMono := by
  intro x y z hx hz hy _ h
  show (mul x z).toNat ≤ (mul y z).toNat
  rw [toNat_mul (fits hx hz), toNat_mul (fits hy hz)]
  exact Nat.mul_le_mul_right _ h

theorem divMono : Statements.divMono := by
  intro x y z h
  show (div x z).toNat ≤ (div y z).toNat
  rw [toNat_div, toNat_div]; exact Nat.div_le_div_right h

theorem divisorMono : Statements.divisorMono := by
  intro y1 y2 x h0 h
  show (div x y2).toNat ≤ (div x y1).toNat
  rw [toNat_div, toNat_div]; exact Nat.div_le_div_left h (pos_of_ne_zero h0)

theorem mulDivBound1 : Statements.mulDivBound1 := by
  intro a x y z ha h hx hz
  subst ha
  have hy : y ≤ uint128 := BitVec.le_trans h hz
  show (div (mul x y) z).toNat ≤ x.toNat
  rw [toNat_div, toNat_mul (fits hx hy)]
  exact Nat.div_le_of_le_mul (Nat.mul_comm z.toNat _ ▸ Nat.mul_le_mul_left _ h)

theorem mulDivBound2 : Statements.mulDivBound2 := by
  intro a x y z ha h hy hz
  exact mulDivBound1 a y x z (ha.trans (mul_comm x y)) h hy hz

theorem mulDivExactR : Statements.mulDivExactR := by
  intro a x z ha h0 hx hz
  subst ha
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_mul (fits hx hz), Nat.mul_div_cancel _ (pos_of_ne_zero h0)]

theorem mulDivExactL : Statements.mulDivExactL := by
  intro a y z ha h0 hz hy
  exact mulDivExactR a y z (ha.trans (mul_comm z y)) h0 hy hz

theorem divModEuclid : Statements.divModEuclid := by
  intro a b h
  have e := Nat.div_add_mod' a.toNat b.toNat
  have q := toNat_quot_mul a b
  rw [toNat_div] at q
  have r := toNat_mod (a := a) h
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add (by rw [q, r, e]; exact a.isLt), q, r, e]

theorem mulModCollapse1 : Statements.mulModCollapse1 := by
  intro a b c h ha hb
  apply BitVec.eq_of_toNat_eq
  rw [toNat_mulmod h, toNat_mod h, toNat_mul (fits ha hb)]

theorem mulModCollapse2 : Statements.mulModCollapse2 := by
  intro a b c h
  show (mulmod a b c).toNat < c.toNat
  rw [toNat_mulmod h]; exact Nat.mod_lt _ (pos_of_ne_zero h)

theorem mulModCollapse3 : Statements.mulModCollapse3 := by
  intro a b c h; exact if_pos h

theorem mulmod_max {a b : Word} (h : a.toNat * b.toNat < 2 ^ 256 - 1) :
    mulmod a b max = mul a b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_mulmod (by decide), toNat_max, toNat_mul (by omega), Nat.mod_eq_of_lt h]

theorem mulModMax : Statements.mulModMax := by
  intro a b ha hb
  exact mulmod_max (Nat.lt_of_le_of_lt (fits_uint128 ha hb) (by decide))

/-- `(x/y - h) * f ≤ x` when `f ≤ y`; `u` stands for `x/y - h`. -/
theorem quotient {x y f u : Word} (hu : u ≤ div x y) (hf : f ≤ y) :
    u.toNat * f.toNat ≤ x.toNat :=
  Nat.le_trans (Nat.mul_le_mul hu hf) (quot_fits x y)

theorem quotient_at {x y f u : Word} (hu : u ≤ div x y) (hf : f ≤ y) (h : mul u f = max) :
    mul u f ≤ x ∧ mulmod u f max = 0 := by
  have le := quotient hu hf
  have e := toNat_mul (Nat.lt_of_le_of_lt le x.isLt)
  refine ⟨show (mul u f).toNat ≤ _ from e ▸ le, BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_mulmod (by decide), ← e, h, Nat.mod_self]; rfl

theorem quotient_below {x y f u : Word} (hu : u ≤ div x y) (hf : f ≤ y) (h : mul u f ≠ max) :
    mul u f ≤ x ∧ mulmod u f max = mul u f := by
  have le := quotient hu hf
  have e := toNat_mul (Nat.lt_of_le_of_lt le x.isLt)
  refine ⟨show (mul u f).toNat ≤ _ from e ▸ le, mulmod_max ?_⟩
  have ne : (mul u f).toNat ≠ 2 ^ 256 - 1 := fun k => h (BitVec.eq_of_toNat_eq k)
  have := (mul u f).isLt
  omega

theorem sub_le_self {d h : Word} (hd : h ≤ d) : sub d h ≤ d := by
  show (sub d h).toNat ≤ d.toNat
  rw [toNat_sub hd]; exact Nat.sub_le _ _

theorem quotMulMod1 : Statements.quotMulMod1 := by
  intro d x y f hd hf h; subst hd; exact quotient_at (BitVec.le_refl _) hf h
theorem quotMulMod2 : Statements.quotMulMod2 := by
  intro d x y f hd hf h; subst hd; exact quotient_below (BitVec.le_refl _) hf h
theorem quotMulModSwap1 : Statements.quotMulModSwap1 := by
  intro d x y f hd hf h; rw [mul_comm f d] at *; rw [mulmod_comm]
  exact quotMulMod1 d x y f hd hf h
theorem quotMulModSwap2 : Statements.quotMulModSwap2 := by
  intro d x y f hd hf h; rw [mul_comm f d] at *; rw [mulmod_comm]
  exact quotMulMod2 d x y f hd hf h
theorem quotSubMulMod1 : Statements.quotSubMulMod1 := by
  intro d x y f h hd hh hf e; subst hd; exact quotient_at (sub_le_self hh) hf e
theorem quotSubMulMod2 : Statements.quotSubMulMod2 := by
  intro d x y f h hd hh hf e; subst hd; exact quotient_below (sub_le_self hh) hf e
theorem quotSubMulModSwap1 : Statements.quotSubMulModSwap1 := by
  intro d x y f h hd hh hf e; rw [mul_comm f] at *; rw [mulmod_comm]
  exact quotSubMulMod1 d x y f h hd hh hf e
theorem quotSubMulModSwap2 : Statements.quotSubMulModSwap2 := by
  intro d x y f h hd hh hf e; rw [mul_comm f] at *; rw [mulmod_comm]
  exact quotSubMulMod2 d x y f h hd hh hf e

theorem divBound : Statements.divBound := by
  intro a b
  show (div a b).toNat ≤ a.toNat
  rw [toNat_div]; exact Nat.div_le_self _ _

theorem productBound : Statements.productBound := by
  intro a b ha hb
  show (mul a b).toNat ≤ _
  rw [toNat_mul (fits ha hb)]; exact fits_uint128 ha hb

theorem roundTrip : Statements.roundTrip := by
  intro e a x b q d m n he hd hn ha hx hau hq hm
  subst he hq hd hm hn
  show (div (mul (div (mul x a) b) b) a).toNat ≤ x.toNat
  rw [toNat_div, toNat_quot_mul]
  have := quot_fits (mul x a) b
  rw [toNat_mul (fits hx hau)] at this
  exact Nat.div_le_of_le_mul (Nat.mul_comm a.toNat _ ▸ this)

theorem toNat_scaled {c x : Word} (h : x ≤ div max c) : (mul c x).toNat = c.toNat * x.toNat :=
  toNat_mul (by have := fits_max_div h; omega)

theorem constMulMono : Statements.constMulMono := by
  intro c x y hx hy h
  show (mul c x).toNat ≤ (mul c y).toNat
  rw [toNat_scaled hx, toNat_scaled hy]; exact Nat.mul_le_mul_left _ h

/-- The coefficient `c1 / c2` of a scaled word fits if `c1` does. -/
theorem fits_coeff {c1 c2 x : Word} (h : x ≤ div max c1) :
    (div c1 c2).toNat * x.toNat < 2 ^ 256 := by
  have := fits_max_div h
  have l : (div c1 c2).toNat ≤ c1.toNat := by rw [toNat_div]; exact Nat.div_le_self _ _
  have := Nat.mul_le_mul_right x.toNat l
  omega

theorem div_zero (a : Word) : div a 0 = 0 := if_pos rfl

theorem constCancel : Statements.constCancel := by
  intro c1 c2 a x hd ha hx
  subst ha
  apply BitVec.eq_of_toNat_eq
  rcases dvd_or_zero hd with z | ⟨k, hk⟩
  · subst z; rw [div_zero, div_zero]; simp [mul]
  · rw [toNat_div, toNat_scaled hx, toNat_mul (fits_coeff hx), toNat_div, hk]
    by_cases z : c2.toNat = 0
    · simp [z]
    · rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

theorem nestedDiv : Statements.nestedDiv := by
  intro c1 c2 a h
  apply BitVec.eq_of_toNat_eq
  have := fits_max_div h
  rw [toNat_div, toNat_div, toNat_div, toNat_mul (by rw [Nat.mul_comm]; omega), Nat.div_div_eq_div_mul]

theorem fracReduce : Statements.fracReduce := by
  intro c1 c2 a x hd ha hx
  subst ha
  apply BitVec.eq_of_toNat_eq
  rcases dvd_or_zero hd with z | ⟨k, hk⟩
  · subst z; rw [div_zero, div_zero]
    simp [mul, toNat_div]
  · rw [toNat_div, toNat_scaled hx, toNat_div, toNat_div, hk]
    by_cases z : c1.toNat = 0
    · simp [z]
    · rw [Nat.mul_div_mul_left _ _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

/-- `(c*m - 1) / c = m - 1` -/
theorem pred_div {c m : Nat} (hc : 0 < c) (hm : 0 < m) : (c * m - 1) / c = m - 1 := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.mul_succ, Nat.add_sub_assoc hc, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega)]; rfl

theorem toNat_scaled_pred {c x : Word} (h1 : 1 ≤ x) (h : x ≤ div max c) (hc : c ≠ 0) :
    (sub (mul c x) 1).toNat = c.toNat * x.toNat - 1 := by
  have e := toNat_scaled h
  have : 0 < c.toNat * x.toNat := Nat.mul_pos (pos_of_ne_zero hc) h1
  rw [toNat_sub (show (1 : Word).toNat ≤ (mul c x).toNat by rw [e]; exact this), e]; rfl

/-- A nonzero word below `max / c` rules out `c = 0`. -/
theorem ne_zero_of_le {c x : Word} (h1 : 1 ≤ x) (h : x ≤ div max c) : c ≠ 0 := by
  intro z; subst z
  rw [div_zero] at h
  exact absurd (Nat.le_trans h1 h) (by decide)

theorem ceilDivCancel : Statements.ceilDivCancel := by
  intro c1 c2 a x h2 hd ha h1 hx
  subst ha
  obtain ⟨k, hk⟩ := (dvd_or_zero hd).resolve_left h2
  have c2p := pos_of_ne_zero h2
  have c1p := pos_of_ne_zero (ne_zero_of_le h1 hx)
  have kp : 0 < k := Nat.pos_of_ne_zero fun z => by subst z; omega
  have co : (div c1 c2).toNat = k := by rw [toNat_div, hk, Nat.mul_div_cancel_left _ c2p]
  have m := toNat_mul (fits_coeff (c2 := c2) hx)
  rw [co] at m
  have p : 0 < k * x.toNat := Nat.mul_pos kp h1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_scaled_pred h1 hx (ne_zero_of_le h1 hx),
    toNat_sub (show (1 : Word).toNat ≤ (mul (div c1 c2) x).toNat by rw [m]; exact p), m, hk,
    Nat.mul_assoc, pred_div c2p p]
  rfl

theorem ceilFracReduce : Statements.ceilFracReduce := by
  intro c1 c2 a x h2 hd ha h1 hx
  subst ha
  have c1n := ne_zero_of_le h1 hx
  have c1p := pos_of_ne_zero c1n
  obtain ⟨k, hk⟩ := (dvd_or_zero hd).resolve_left c1n
  have kp : 0 < k := Nat.pos_of_ne_zero fun z => by
    subst z; exact absurd (pos_of_ne_zero h2) (by omega)
  have x1 : 1 ≤ x.toNat := h1
  have co : (div x (div c2 c1)).toNat = x.toNat / k := by
    rw [toNat_div, toNat_div, hk, Nat.mul_div_cancel_left _ c1p]
  have dv : (div (sub (mul c1 x) 1) c2).toNat = (x.toNat - 1) / k := by
    rw [toNat_div, toNat_scaled_pred h1 hx c1n, hk, ← Nat.div_div_eq_div_mul, pred_div c1p h1]
  have step : x.toNat / k ≤ (x.toNat - 1) / k + 1 := by
    rw [← Nat.add_div_right _ kp]; exact Nat.div_le_div_right (by omega)
  have small : (x.toNat - 1) / k ≤ x.toNat - 1 := Nat.div_le_self _ _
  have := x.isLt
  constructor
  · show (div _ _).toNat ≤ (div _ _).toNat
    rw [dv, co]; exact Nat.div_le_div_right (Nat.sub_le _ _)
  · show (div _ _).toNat ≤ (add _ _).toNat
    rw [toNat_add (by rw [dv]; show _ + 1 < _; omega), dv, co]; exact step

theorem remBound1 : Statements.remBound1 := by
  intro a b
  show (mod a b).toNat ≤ a.toNat
  by_cases h : b = 0
  · subst h; rw [mod_zero]; exact Nat.zero_le _
  · rw [toNat_mod h]; exact Nat.mod_le _ _

theorem remBound2 : Statements.remBound2 := by
  intro a b h
  show (mod a b).toNat < b.toNat
  rw [toNat_mod h]; exact Nat.mod_lt _ (pos_of_ne_zero h)

theorem constDivBound1 : Statements.constDivBound1 := by
  intro c a m x hm hx h
  subst hm
  have h : a.toNat ≤ (mul c x).toNat := h
  rw [toNat_scaled hx] at h
  show (div a c).toNat ≤ x.toNat
  rw [toNat_div]; exact Nat.div_le_of_le_mul h

theorem constDivBound2 : Statements.constDivBound2 := by
  intro c a m x hm hx h
  subst hm
  by_cases z : c = 0
  · subst z; rw [div_zero] at hx ⊢; exact hx
  have h : (mul c x).toNat ≤ a.toNat := h
  rw [toNat_scaled hx, Nat.mul_comm] at h
  show x.toNat ≤ (div a c).toNat
  rw [toNat_div]; exact (Nat.le_div_iff_mul_le (pos_of_ne_zero z)).2 h

theorem telescope : Statements.telescope := by
  intro k c a b hd ha hb hk
  have hk' : k.toNat ≤ b.toNat := hk
  have bk : sub b k ≤ b := sub_le_self hk
  have f := fits ha hb
  have g := fits ha (BitVec.le_trans bk hb)
  have s := toNat_sub hk
  by_cases z : c = 0
  · subst z; simp only [div_zero, mul, add]; simp
  have cp := pos_of_ne_zero z
  obtain ⟨m, hm⟩ := (dvd_or_zero hd).resolve_left z
  have co : (div k c).toNat = m := by rw [toNat_div, hm, Nat.mul_div_cancel_left _ cp]
  have mk : m ≤ k.toNat := co ▸ by rw [toNat_div]; exact Nat.div_le_self _ _
  have split : a.toNat * b.toNat = a.toNat * (b.toNat - k.toNat) + c.toNat * (m * a.toNat) := by
    rw [← Nat.mul_assoc, ← hm, Nat.mul_comm k.toNat, ← Nat.mul_add]; congr 1; omega
  have quot : a.toNat * b.toNat / c.toNat
      = a.toNat * (b.toNat - k.toNat) / c.toNat + m * a.toNat := by
    rw [split, Nat.add_mul_div_left _ _ cp]
  have ma : m * a.toNat < 2 ^ 256 := by
    have := Nat.mul_le_mul_left a.toNat (Nat.le_trans mk hk')
    rw [Nat.mul_comm]; omega
  have r1 : (mul (div k c) a).toNat = m * a.toNat := by rw [toNat_mul (co ▸ ma), co]
  have r2 : (div (mul a (sub b k)) c).toNat = a.toNat * (b.toNat - k.toNat) / c.toNat := by
    rw [toNat_div, toNat_mul g, s]
  have le := Nat.div_le_self (a.toNat * b.toNat) c.toNat
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add (by rw [r1, r2]; omega), r1, r2, toNat_div, toNat_mul f, quot]

theorem divStep1 : Statements.divStep1 := by
  intro k x z _ hk
  exact divMono _ _ z (sub_le_self hk)

theorem divStep2 : Statements.divStep2 := by
  intro k x z hz hk
  have zp := pos_of_ne_zero hz
  have hk' : k.toNat ≤ x.toNat := hk
  have s := toNat_sub hk
  have d : (div (sub x k) z).toNat = (x.toNat - k.toNat) / z.toNat := by rw [toNat_div, s]
  have := Nat.div_le_self (x.toNat - k.toNat) z.toNat
  have := x.isLt
  show (div x z).toNat ≤ (add _ _).toNat
  rw [toNat_add (by rw [d]; omega), d, toNat_div, ← Nat.add_mul_div_right _ _ zp]
  apply Nat.div_le_div_right
  have := Nat.le_mul_of_pos_right k.toNat zp
  omega

theorem remCancel : Statements.remCancel := by
  intro r c a q hr ha hq
  subst ha
  have hr : r.toNat < c.toNat := hr
  have hq : q.toNat ≤ (div (sub max r) c).toNat := hq
  have rm : r ≤ max := by show r.toNat ≤ _; rw [toNat_max]; have := r.isLt; omega
  rw [toNat_div, toNat_sub rm, toNat_max] at hq
  have cq := Nat.le_trans (Nat.mul_le_mul_left c.toNat hq) (Nat.mul_div_le _ _)
  have := r.isLt
  have m := toNat_mul (show c.toNat * q.toNat < 2 ^ 256 by omega)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_div, toNat_add (by rw [m]; omega), m, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hr, Nat.zero_add]

end Hevm.AbstractLemmas

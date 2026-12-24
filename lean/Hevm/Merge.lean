import EvmSemantics.EVM.StepDeterminism
import EvmSemantics.EVM.BigStep
import Hevm.Spec

/-! Merging the two sides of a `JUMPI`, as `src/EVM/Merge.hs` does, against the EVM specification. -/

namespace Hevm.Merge
open EvmSemantics EvmSemantics.EVM

variable {Env : Type}

/-- A symbolic word is a function of the inputs that the path condition allows. -/
abbrev Term (Env : Type) := Env → UInt256

/-- A symbolic machine. `rest` is all of it but the program counter and the stack, and
`fresh` counts the variables that stand for values hevm does not know, e.g. of `GAS`. -/
structure VM (Env : Type) where
  pc : Nat
  stack : List (Term Env)
  rest : Env → State
  fresh : Nat

/-- The machine that a symbolic one stands for, given the inputs. -/
def conc (ρ : Env) (v : VM Env) : State :=
  { v.rest ρ with pc := UInt256.ofNat v.pc, stack := v.stack.map (· ρ) }

def withGas (s : State) (g : Nat) : State := { s with gasAvailable := g }

/-- `s` runs to `t`, with as much gas left as wanted if it starts with enough. Symbolic
execution does not track gas. -/
def Reaches (s t : State) : Prop :=
  ∀ left, ∃ need, ∀ g, need ≤ g → ∃ g', left ≤ g' ∧ Steps (withGas s g) (withGas t g')

theorem Reaches.refl (s : State) : Reaches s s :=
  fun left => ⟨left, fun g h => ⟨g, h, .refl _⟩⟩

theorem Reaches.trans {s t u : State} (h : Reaches s t) (h' : Reaches t u) : Reaches s u := by
  intro left
  obtain ⟨n, hn⟩ := h' left
  obtain ⟨m, hm⟩ := h n
  refine ⟨m, fun g hg => ?_⟩
  obtain ⟨g1, h1, s1⟩ := hm g hg
  obtain ⟨g2, h2, s2⟩ := hn g1 h1
  exact ⟨g2, h2, s1.append s2⟩

/-- hevm's `exec1` under the assumption that a side of the branch makes, `none` if it stops. -/
abbrev Exec (Env : Type) := (Env → Prop) → VM Env → Option (VM Env)

/-- What the merge needs of `exec1`: a step that makes up no value is one of the EVM. -/
def Sound (exec1 : Exec Env) : Prop :=
  ∀ A v v', exec1 A v = some v' →
    v.fresh ≤ v'.fresh ∧ (v'.fresh = v.fresh → ∀ ρ, A ρ → Reaches (conc ρ v) (conc ρ v'))

inductive Visits (exec1 : Exec Env) (A : Env → Prop) : VM Env → VM Env → Prop
  | refl v : Visits exec1 A v v
  | step {v v' w} : exec1 A v = some v' → Visits exec1 A v' w → Visits exec1 A v w

theorem Visits.fresh_le {exec1 : Exec Env} (sound : Sound exec1) {A v w}
    (h : Visits exec1 A v w) : v.fresh ≤ w.fresh := by
  induction h with
  | refl => exact Nat.le_refl _
  | step e _ ih => exact Nat.le_trans (sound _ _ _ e).1 ih

theorem Visits.reaches {exec1 : Exec Env} (sound : Sound exec1) {A v w}
    (h : Visits exec1 A v w) (same : w.fresh = v.fresh) {ρ : Env} (hA : A ρ) :
    Reaches (conc ρ v) (conc ρ w) := by
  induction h with
  | refl => exact .refl _
  | step e r ih =>
    have a := (sound _ _ _ e).1
    have b := r.fresh_le sound
    exact ((sound _ _ _ e).2 (by omega) ρ hA).trans (ih (by omega))

/-- `v` is about to run a `JUMPI` to the literal `target`. -/
structure AtJumpi (v : VM Env) (target : Nat) (cond : Term Env) (rest : List (Term Env)) : Prop where
  stack : v.stack = (fun _ => UInt256.ofNat target) :: cond :: rest
  small : target < 2 ^ 256
  height : v.stack.length ≤ 1024
  op : ∀ ρ, (conc ρ v).decodedOp = some .JUMPI
  running : ∀ ρ, (conc ρ v).halt = .Running
  bytecode : ∀ ρ, Precompile.isPrecompileWithConfig (conc ρ v).executionEnv.precompileConfig
    (conc ρ v).executionEnv.fork (conc ρ v).executionEnv.codeAddr = false

/-- Where the side that jumps starts, `none` if it does not. -/
abbrev Jump (Env : Type) := VM Env → Nat → List (Term Env) → Option (VM Env)

/-- hevm's `checkJump`. -/
def checkJump (valid : Nat → Bool) : Jump Env := fun v target rest =>
  if valid target then some { v with pc := target, stack := rest } else none

/-- What the merge did before: https://github.com/argotorg/hevm/issues/1305 -/
def assignPc : Jump Env := fun v target rest => some { v with pc := target, stack := rest }

def fallThrough (v : VM Env) (rest : List (Term Env)) : VM Env := { v with pc := v.pc + 1, stack := rest }

def ite (cond t f : Term Env) : Term Env := fun ρ => if (cond ρ).toNat = 0 then f ρ else t ρ

/-- `m` is a merge of the two sides of the `JUMPI` at `v`. How hevm looks for the states
`vt` and `vf` where the sides meet does not matter, so any that pass the checks will do. -/
structure Merges (jump : Jump Env) (exec1 : Exec Env) (v : VM Env) (target : Nat) (cond : Term Env)
    (rest : List (Term Env)) (vt vf m : VM Env) : Prop where
  taken : ∃ start, jump v target rest = some start ∧ Visits exec1 (fun ρ => (cond ρ).toNat ≠ 0) start vt
  notTaken : Visits exec1 (fun ρ => (cond ρ).toNat = 0) (fallThrough v rest) vf
  pc : vt.pc = vf.pc
  depth : vt.stack.length = vf.stack.length
  sameT : vt.rest = v.rest ∧ vt.fresh = v.fresh
  sameF : vf.rest = v.rest ∧ vf.fresh = v.fresh
  merged : m = { v with pc := vt.pc, stack := List.zipWith (ite cond) vt.stack vf.stack }

theorem eval_ite_true {cond : Term Env} {ρ : Env} (h : (cond ρ).toNat ≠ 0) :
    ∀ {t f : List (Term Env)}, t.length = f.length →
      (List.zipWith (ite cond) t f).map (· ρ) = t.map (· ρ)
  | [], [], _ => rfl
  | a :: t, b :: f, e => by
    simp only [List.zipWith_cons_cons, List.map_cons, eval_ite_true h (Nat.succ.inj e), ite, if_neg h]

theorem eval_ite_false {cond : Term Env} {ρ : Env} (h : (cond ρ).toNat = 0) :
    ∀ {t f : List (Term Env)}, t.length = f.length →
      (List.zipWith (ite cond) t f).map (· ρ) = f.map (· ρ)
  | [], [], _ => rfl
  | a :: t, b :: f, e => by
    simp only [List.zipWith_cons_cons, List.map_cons, eval_ite_false h (Nat.succ.inj e), ite, if_pos h]

/-- The `ITE` of a merge is the one that the simplifier's rules are proven for. -/
theorem spec_ite (cond t f : Term Env) (ρ : Env) :
    ofSpec (ite cond t f ρ) = Hevm.ite (ofSpec (cond ρ)) (ofSpec (t ρ)) (ofSpec (f ρ)) := by
  unfold ite Hevm.ite
  simp only [ofSpec_eq_zero]; split <;> rfl

theorem taken_step {v : VM Env} {target cond rest} (at_ : AtJumpi v target cond rest) {ρ : Env}
    (c : (cond ρ).toNat ≠ 0)
    (valid : Decode.isValidJumpDest (conc ρ v).executionEnv.code target = true) :
    Reaches (conc ρ v) (conc ρ { v with pc := target, stack := rest }) := by
  intro left
  refine ⟨left + Gas.baseCost (conc ρ v).fork .JUMPI, fun g hg =>
    ⟨g - Gas.baseCost (conc ρ v).fork .JUMPI, by omega, .trans (.running (at_.running ρ) (at_.bytecode ρ)
      (.jumpi_taken (withGas (conc ρ v) g) (UInt256.ofNat target) (cond ρ) (rest.map (· ρ))
        (at_.op ρ) (by show _ ≤ g; exact Nat.le_trans (Nat.le_add_left _ _) hg) ?_ c ?_ ?_)) (.refl _)⟩⟩
  · simp [conc, withGas, at_.stack]
  · rw [show (UInt256.ofNat target).toNat = target from Nat.mod_eq_of_lt at_.small]; exact valid
  · have := at_.height
    simp only [conc, withGas, List.length_map]
    exact Nat.le_trans (Nat.add_le_add_right this _) (by decide)

theorem pc_succ (n : Nat) : (UInt256.ofNat n).succ = UInt256.ofNat (n + 1) := by
  apply ofSpec_injective
  apply BitVec.eq_of_toNat_eq
  show (n % 2 ^ 256 + 1) % 2 ^ 256 = (n + 1) % 2 ^ 256
  omega

theorem not_taken_step {v : VM Env} {target cond rest} (at_ : AtJumpi v target cond rest) {ρ : Env}
    (c : (cond ρ).toNat = 0) : Reaches (conc ρ v) (conc ρ (fallThrough v rest)) := by
  intro left
  have step : ∀ g, Gas.baseCost (conc ρ v).fork .JUMPI ≤ g →
      Step (withGas (conc ρ v) g)
        (withGas (conc ρ (fallThrough v rest)) (g - Gas.baseCost (conc ρ v).fork .JUMPI)) := by
    intro g hg
    have := StepRunning.jumpi_notTaken (withGas (conc ρ v) g) (UInt256.ofNat target) (cond ρ)
      (rest.map (· ρ)) (at_.op ρ) hg (by simp [conc, withGas, at_.stack]) (fun h => h c) (by
        have := at_.height
        simp only [conc, withGas, List.length_map]
        exact Nat.le_trans (Nat.add_le_add_right this _) (by decide))
    rw [show (withGas (conc ρ v) g).pc.succ = UInt256.ofNat (v.pc + 1) from pc_succ v.pc] at this
    exact .running (at_.running ρ) (at_.bytecode ρ) this
  exact ⟨left + Gas.baseCost (conc ρ v).fork .JUMPI, fun g hg =>
    ⟨g - Gas.baseCost (conc ρ v).fork .JUMPI, by omega, .trans (step g (by omega)) (.refl _)⟩⟩

theorem merge_sound {exec1 : Exec Env} (sound : Sound exec1) {v : VM Env} {target cond rest vt vf m}
    (at_ : AtJumpi v target cond rest) {valid : Nat → Bool}
    (hvalid : ∀ ρ n, valid n = Decode.isValidJumpDest (conc ρ v).executionEnv.code n)
    (h : Merges (checkJump valid) exec1 v target cond rest vt vf m) (ρ : Env) :
    Reaches (conc ρ v) (conc ρ m) := by
  obtain ⟨start, hs, visits⟩ := h.taken
  by_cases c : (cond ρ).toNat = 0
  · have e : conc ρ m = conc ρ vf := by
      simp only [h.merged, conc, eval_ite_false c h.depth, h.pc, h.sameF.1]
    rw [e]
    exact (not_taken_step at_ c).trans (h.notTaken.reaches sound h.sameF.2 c)
  · have e : conc ρ m = conc ρ vt := by
      simp only [h.merged, conc, eval_ite_true c h.depth, h.sameT.1]
    rw [e]
    unfold checkJump at hs
    split at hs
    · next ok =>
      cases hs
      exact (taken_step at_ c (hvalid ρ target ▸ ok)).trans (visits.reaches sound h.sameT.2 c)
    · cases hs

/-! ## Issue 1305 -/

/-- Program A of the issue. Its `JUMPI`, at 8, goes to 9, which is a `PUSH1`. -/
def program : ByteArray :=
  ⟨#[0x5f, 0x35, 0x5f, 0x52, 0x5f, 0x35, 0x60, 0x09, 0x57, 0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

/-- At that `JUMPI`, with any word as the condition. -/
def atIssue : VM UInt256 where
  pc := 8
  stack := [fun _ => UInt256.ofNat 9, id]
  rest := fun _ => { (default : State) with
    executionEnv := { (default : ExecutionEnv) with code := program }
    halt := .Running, callStack := [] }
  fresh := 0

theorem atIssue_jumpi : AtJumpi atIssue 9 id [] where
  stack := rfl
  small := by decide
  height := by decide
  op := fun _ => rfl
  running := fun _ => rfl
  bytecode := fun _ => rfl

/-- The merge that hevm made. The sides meet at 9 before any instruction runs. -/
def issueMerge : VM UInt256 := { atIssue with pc := 9, stack := [] }

theorem issue_merges : Merges assignPc (fun _ _ => none) atIssue 9 id [] issueMerge issueMerge issueMerge where
  taken := ⟨_, rfl, .refl _⟩
  notTaken := .refl _
  pc := rfl
  depth := rfl
  sameT := ⟨rfl, rfl⟩
  sameF := ⟨rfl, rfl⟩
  merged := rfl

/-- Without the check of the target, `merge_sound` is false. -/
theorem assignPc_unsound : ¬ Reaches (conc (UInt256.ofNat 1) atIssue) (conc (UInt256.ofNat 1) issueMerge) := by
  intro h
  obtain ⟨need, h⟩ := h 0
  let g := need + Gas.baseCost (conc (UInt256.ofNat 1) atIssue).fork .JUMPI
  obtain ⟨g', -, run⟩ := h g (Nat.le_add_right _ _)
  have halts := Step.running (s := withGas (conc (UInt256.ofNat 1) atIssue) g) rfl rfl
    (.jumpiBadDest _ (UInt256.ofNat 9) (UInt256.ofNat 1) [] rfl (show 2 + Operation.pushArity .JUMPI ≤ 1024 + Operation.popArity .JUMPI by decide)
      (Nat.le_add_left _ _) rfl (by unfold UInt256.isTrue; decide)
      (show Decode.isValidJumpDest program 9 = false by decide +kernel))
  generalize e : withGas (conc (UInt256.ofNat 1) issueMerge) g' = t at run
  cases run with
  | refl => exact absurd (show 9 = 8 from congrArg (·.pc.toNat) e) (by decide)
  | trans st more =>
    cases step_deterministic st halts
    cases more with
    | refl => exact absurd (congrArg (·.halt) e) (by intro x; cases x)
    | trans st' _ => exact st'.not_from_done (by intro x; cases x) rfl

/-- With the check, hevm does not merge there. -/
theorem checkJump_rejects : checkJump (Decode.isValidJumpDest program) atIssue 9 [] = none := by
  decide +kernel

end Hevm.Merge

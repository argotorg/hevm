import Hevm

/-! Axioms allowed: Lean's three standard ones. A proof by `bv_decide` adds one more, and shows here. -/

/-- info: 'Hevm.AbstractLemmas.all_proven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Hevm.AbstractLemmas.all_proven

/-- info: 'Hevm.Rules.all_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hevm.Rules.all_proven

/-- info: 'Hevm.Merge.merge_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hevm.Merge.merge_sound

/-- info: 'Hevm.Merge.assignPc_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hevm.Merge.assignPc_unsound

namespace Hevm
theorem spec_agrees : True := by
  have := @spec_add
  have := @spec_sub
  have := @spec_mul
  have := @spec_div
  have := @spec_mod
  have := @spec_addmod
  have := @spec_mulmod
  have := @spec_exp
  have := @spec_and
  have := @spec_or
  have := @spec_xor
  have := @spec_not
  have := @spec_lt
  have := @spec_gt
  have := @spec_eq
  have := @spec_iszero
  have := @spec_slt
  have := @spec_sgt
  have := @spec_sdiv
  have := @spec_smod
  have := @spec_shl
  have := @spec_shr
  have := @spec_sar
  have := @spec_clz
  have := @spec_sex
  trivial
end Hevm

/-- info: 'Hevm.spec_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hevm.spec_agrees

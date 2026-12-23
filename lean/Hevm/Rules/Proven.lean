-- Generated from `tables` in src/EVM/Rules.hs by test/scripts/lean-export.sh. Do not edit.
import Hevm.Rules.Proofs

namespace Hevm.Rules

theorem all_proven :
    Statements.iszero_not3 ∧
    Statements.iszero_not2Lt ∧
    Statements.iszero_not2Eq ∧
    Statements.iszero_not2 ∧
    Statements.iszero_xor ∧
    Statements.iszero_sub ∧
    Statements.iszero_or ∧
    Statements.iszero_addLit ∧
    Statements.iszero_not ∧
    Statements.iszero_mulOdd ∧
    Statements.ite_false ∧
    Statements.ite_true ∧
    Statements.ite_same ∧
    Statements.ite_iszero ∧
    Statements.ite_zeroOne ∧
    Statements.ite_oneZero ∧
    Statements.ite_nestThen ∧
    Statements.ite_nestElse ∧
    Statements.ite_thenIsZero ∧
    Statements.ite_elseIsZero ∧
    Statements.ite_elseCond ∧
    Statements.eqLit_add ∧
    Statements.eqLit_sub ∧
    Statements.eqLit_xor ∧
    Statements.eqLit_not ∧
    Statements.eq_addAdd ∧
    Statements.eq_notNot ∧
    Statements.eq_addLeft ∧
    Statements.eq_addRight ∧
    Statements.eq_subLeft ∧
    Statements.eq_litSame ∧
    Statements.eq_litDiffer ∧
    Statements.eq_zeroSub ∧
    Statements.eq_zeroXor ∧
    Statements.eq_leftAdd ∧
    Statements.eq_rightAdd ∧
    Statements.eq_leftSub ∧
    Statements.overflow_ltAdd ∧
    Statements.overflow_addLt ∧
    Statements.overflow_ltSub ∧
    Statements.overflow_subLt ∧
    Statements.overflow_roundDown ∧
    Statements.ltSelf_lt ∧
    Statements.ltSelf_slt ∧
    Statements.ltSelf_gt ∧
    Statements.ltSelf_geq ∧
    Statements.ltSelf_leq ∧
    Statements.ltSelf_sgt ∧
    Statements.compare_ltZero ∧
    Statements.compare_maxLt ∧
    Statements.compare_ltOne ∧
    Statements.compare_sltMin ∧
    Statements.compare_maxSlt :=
  ⟨iszero_not3,
   iszero_not2Lt,
   iszero_not2Eq,
   iszero_not2,
   iszero_xor,
   iszero_sub,
   iszero_or,
   iszero_addLit,
   iszero_not,
   iszero_mulOdd,
   ite_false,
   ite_true,
   ite_same,
   ite_iszero,
   ite_zeroOne,
   ite_oneZero,
   ite_nestThen,
   ite_nestElse,
   ite_thenIsZero,
   ite_elseIsZero,
   ite_elseCond,
   eqLit_add,
   eqLit_sub,
   eqLit_xor,
   eqLit_not,
   eq_addAdd,
   eq_notNot,
   eq_addLeft,
   eq_addRight,
   eq_subLeft,
   eq_litSame,
   eq_litDiffer,
   eq_zeroSub,
   eq_zeroXor,
   eq_leftAdd,
   eq_rightAdd,
   eq_leftSub,
   overflow_ltAdd,
   overflow_addLt,
   overflow_ltSub,
   overflow_subLt,
   overflow_roundDown,
   ltSelf_lt,
   ltSelf_slt,
   ltSelf_gt,
   ltSelf_geq,
   ltSelf_leq,
   ltSelf_sgt,
   compare_ltZero,
   compare_maxLt,
   compare_ltOne,
   compare_sltMin,
   compare_maxSlt⟩

end Hevm.Rules

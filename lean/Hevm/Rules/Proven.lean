-- Generated from `tables` and `propTables` in src/EVM/Rules.hs by test/scripts/lean-export.sh. Do not edit.
import Hevm.Rules.Proofs

namespace Hevm.Rules

set_option maxRecDepth 8192 in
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
    Statements.eq_same ∧
    Statements.eq_zero ∧
    Statements.overflow_maxGeq ∧
    Statements.overflow_maxLt ∧
    Statements.overflow_ltAdd ∧
    Statements.overflow_addLt ∧
    Statements.overflow_ltSub ∧
    Statements.overflow_subLt ∧
    Statements.overflow_roundDown ∧
    Statements.overflow_roundDownMasked ∧
    Statements.overflow_roundDownMasked2 ∧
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
    Statements.compare_maxSlt ∧
    Statements.sex_twice ∧
    Statements.sex_zero ∧
    Statements.mod_zero ∧
    Statements.mod_one ∧
    Statements.mod_szero ∧
    Statements.mod_sone ∧
    Statements.modSelf_mod ∧
    Statements.modSelf_smod ∧
    Statements.modSelf_zeroMod ∧
    Statements.modSelf_zeroSmod ∧
    Statements.modSelf_mulmodL ∧
    Statements.modSelf_mulmodR ∧
    Statements.modSelf_mulmodZero ∧
    Statements.modSelf_addmodL ∧
    Statements.modSelf_addmodR ∧
    Statements.modSelf_addmodZero ∧
    Statements.collect_andAnd ∧
    Statements.collect_addSubLit ∧
    Statements.collect_addSub ∧
    Statements.collect_subSubLit ∧
    Statements.collect_subSub ∧
    Statements.collect_litSubSub ∧
    Statements.collect_subLits ∧
    Statements.collect_subAdd ∧
    Statements.collect_addSubR ∧
    Statements.collect_addCancelR ∧
    Statements.collect_addCancelL ∧
    Statements.collect_subAddL ∧
    Statements.collect_subAddR ∧
    Statements.collect_subSubSelf ∧
    Statements.collect_xorCancel1 ∧
    Statements.collect_xorCancel2 ∧
    Statements.collect_xorCancel3 ∧
    Statements.collect_xorCancel4 ∧
    Statements.collect_orDup1 ∧
    Statements.collect_orDup2 ∧
    Statements.collect_andDup1 ∧
    Statements.collect_andDup2 ∧
    Statements.collect_orNot ∧
    Statements.collect_notOr ∧
    Statements.collect_xorNot ∧
    Statements.collect_notXor ∧
    Statements.collect_addNot ∧
    Statements.collect_notAdd ∧
    Statements.collect_mulAdd ∧
    Statements.collect_addAdd ∧
    Statements.collect_mulMul ∧
    Statements.collect_xorXor ∧
    Statements.sum_cancelL ∧
    Statements.sum_cancelR ∧
    Statements.addSub_subSubL ∧
    Statements.addSub_subSubR ∧
    Statements.addSub_addNot ∧
    Statements.addSub_subNot ∧
    Statements.addSub_addZero ∧
    Statements.addSub_zeroAdd ∧
    Statements.addSub_subSame ∧
    Statements.addSub_subZero ∧
    Statements.shiftOut_shl ∧
    Statements.shiftOut_shr ∧
    Statements.shiftOut_shrShr ∧
    Statements.shift_shlShl ∧
    Statements.shift_sarSar ∧
    Statements.shift_shlShrMore ∧
    Statements.shift_shlShrLess ∧
    Statements.shift_shrShlMore ∧
    Statements.shift_shrShlLess ∧
    Statements.shift_shlShr ∧
    Statements.shift_shrShl ∧
    Statements.shift_shrMul ∧
    Statements.shift_shlBy0 ∧
    Statements.shift_shl0 ∧
    Statements.shift_shrBy0 ∧
    Statements.shift_shr0 ∧
    Statements.shift_sarMax ∧
    Statements.shift_sarBy0 ∧
    Statements.shift_sar0 ∧
    Statements.xorNot_same ∧
    Statements.xorNot_zeroXor ∧
    Statements.xorNot_maxXor ∧
    Statements.xorNot_notNot ∧
    Statements.xorNot_notAdd ∧
    Statements.xorNot_notSub ∧
    Statements.xorNot_notXor ∧
    Statements.andOr_andOr1 ∧
    Statements.andOr_andOr2 ∧
    Statements.andOr_andSame ∧
    Statements.andOr_andNot ∧
    Statements.andOr_notAnd ∧
    Statements.andOr_zeroAnd ∧
    Statements.andOr_andZero ∧
    Statements.andOr_maxAnd ∧
    Statements.andOr_andMax ∧
    Statements.andOr_orAnd1 ∧
    Statements.andOr_orAnd2 ∧
    Statements.andOr_orSame ∧
    Statements.andOr_zeroOr ∧
    Statements.andOr_orZero ∧
    Statements.andOr_maxOr ∧
    Statements.andOr_orMax ∧
    Statements.mulDiv_maxSame ∧
    Statements.mulDiv_minSame ∧
    Statements.mulDiv_zeroMin ∧
    Statements.mulDiv_zeroMul ∧
    Statements.mulDiv_oneMul ∧
    Statements.mulDiv_maxMul ∧
    Statements.mulDiv_zeroDiv ∧
    Statements.mulDiv_divZero ∧
    Statements.mulDiv_divOne ∧
    Statements.mulDiv_zeroSdiv ∧
    Statements.mulDiv_sdivZero ∧
    Statements.mulDiv_sdivOne ∧
    Statements.mulDiv_divDivBig ∧
    Statements.mulDiv_divDiv ∧
    Statements.exp_zero ∧
    Statements.exp_one ∧
    Statements.exp_oneExp ∧
    Statements.exp_mulMod ∧
    Statements.exp_mod ∧
    Statements.exp_mulAnd ∧
    Statements.exp_and ∧
    Statements.exp_two ∧
    Statements.power_mod ∧
    Statements.power_div ∧
    Statements.bit_eq ∧
    Statements.bit_ltOnes ∧
    Statements.bit_ltLow ∧
    Statements.bit_onesLt ∧
    Statements.bit_lowLt ∧
    Statements.bit_and ∧
    Statements.bit_mask ∧
    Statements.bit_or ∧
    Statements.bit_shl ∧
    Statements.bit_shr ∧
    Statements.masked_fieldDiv ∧
    Statements.masked_fieldShr ∧
    Statements.masked_hiddenAnd ∧
    Statements.masked_hiddenShr ∧
    Statements.masked_hiddenShl ∧
    Statements.odd_mul ∧
    Statements.scale_div ∧
    Statements.knownMask_zero ∧
    Statements.knownMask_keep ∧
    Statements.knownCompare_above ∧
    Statements.knownCompare_below ∧
    Statements.order_gt ∧
    Statements.order_geq ∧
    Statements.order_ltZero ∧
    Statements.order_zeroLeq ∧
    Statements.order_leqMax ∧
    Statements.order_maxLt ∧
    Statements.order_ltSelf ∧
    Statements.order_leqSelf ∧
    Statements.order_litLt ∧
    Statements.order_litGeq ∧
    Statements.order_litLeq ∧
    Statements.order_litGt ∧
    Statements.bound_leqMaxL ∧
    Statements.bound_leqMaxR ∧
    Statements.bound_subLeq ∧
    Statements.bound_leqZero ∧
    Statements.bound_maxLitLt ∧
    Statements.bound_ltAdd ∧
    Statements.bound_leqAdd ∧
    Statements.bound_addLt ∧
    Statements.bound_addLeq ∧
    Statements.bound_ltSub ∧
    Statements.bound_leqSub ∧
    Statements.bound_subLt ∧
    Statements.propBit_ltOnes ∧
    Statements.propBit_onesLt ∧
    Statements.propBit_leqOnes ∧
    Statements.propBit_onesLeq ∧
    Statements.propBit_ltLow ∧
    Statements.propBit_lowLt ∧
    Statements.propBit_leqLow ∧
    Statements.propBit_lowLeq ∧
    Statements.propBit_eq ∧
    Statements.iteOrder_eqIteBoth ∧
    Statements.iteOrder_eqIteNone ∧
    Statements.iteOrder_eqIteThen ∧
    Statements.iteOrder_eqIteElse ∧
    Statements.iteOrder_ltIteBoth ∧
    Statements.iteOrder_ltIteNone ∧
    Statements.iteOrder_ltIteThen ∧
    Statements.iteOrder_ltIteElse ∧
    Statements.iteOrder_iteLtBoth ∧
    Statements.iteOrder_iteLtNone ∧
    Statements.iteOrder_iteLtThen ∧
    Statements.iteOrder_iteLtElse ∧
    Statements.iteOrder_leqIteBoth ∧
    Statements.iteOrder_leqIteNone ∧
    Statements.iteOrder_leqIteThen ∧
    Statements.iteOrder_leqIteElse ∧
    Statements.iteOrder_iteLeqBoth ∧
    Statements.iteOrder_iteLeqNone ∧
    Statements.iteOrder_iteLeqThen ∧
    Statements.iteOrder_iteLeqElse ∧
    Statements.iteOrder_eqThen ∧
    Statements.iteOrder_eqNotThen ∧
    Statements.iteOrder_eqElse ∧
    Statements.iteOrder_eqNotElse ∧
    Statements.iteOrder_ltBoolLt ∧
    Statements.iteOrder_ltBoolSlt ∧
    Statements.iteOrder_ltBoolEq ∧
    Statements.iteOrder_ltBoolIsZero ∧
    Statements.propEq_add ∧
    Statements.propEq_sub ∧
    Statements.propEq_xor ∧
    Statements.propEq_not ∧
    Statements.propEq_addAdd ∧
    Statements.propEq_notNot ∧
    Statements.propEq_oneEq ∧
    Statements.propEq_oneLt ∧
    Statements.propEq_oneIsZero ∧
    Statements.propEq_zeroIsZeroLt ∧
    Statements.propEq_zeroIsZeroSlt ∧
    Statements.propEq_zeroIsZeroEq ∧
    Statements.propEq_zeroIsZeroIsZero ∧
    Statements.propEq_zeroIsZero ∧
    Statements.propEq_zeroEq ∧
    Statements.propEq_zeroLt ∧
    Statements.propEq_zeroSub ∧
    Statements.propEq_zeroOr ∧
    Statements.propEq_selfAdd ∧
    Statements.propOdd_mul ∧
    Statements.propLogic_orNotAnd ∧
    Statements.propLogic_orAndNot ∧
    Statements.propLogic_leqOrZero ∧
    Statements.propLogic_zeroOrLeq ∧
    Statements.propLogic_leqOrGt ∧
    Statements.propLogic_notTrue ∧
    Statements.propLogic_notFalse ∧
    Statements.propLogic_notNot ∧
    Statements.propLogic_notGt ∧
    Statements.propLogic_notGeq ∧
    Statements.propLogic_notLt ∧
    Statements.propLogic_notLeq ∧
    Statements.propLogic_notAnd ∧
    Statements.propLogic_notOr ∧
    Statements.propLogic_notOneLt ∧
    Statements.propLogic_notOneSlt ∧
    Statements.propLogic_notOneEq ∧
    Statements.propLogic_notOneIsZero ∧
    Statements.propLogic_notZeroLt ∧
    Statements.propLogic_notZeroSlt ∧
    Statements.propLogic_notZeroEq ∧
    Statements.propLogic_notZeroIsZero ∧
    Statements.propLogic_falseAnd ∧
    Statements.propLogic_andFalse ∧
    Statements.propLogic_trueAnd ∧
    Statements.propLogic_andTrue ∧
    Statements.propLogic_trueOr ∧
    Statements.propLogic_orTrue ∧
    Statements.propLogic_orFalse ∧
    Statements.propLogic_falseOr ∧
    Statements.propLogic_andOrL ∧
    Statements.propLogic_andOrR ∧
    Statements.propLogic_orAndL ∧
    Statements.propLogic_orAndR ∧
    Statements.propLogic_implTrue ∧
    Statements.propLogic_trueImpl ∧
    Statements.propLogic_falseImpl ∧
    Statements.propLogic_implSelf ∧
    Statements.knownMul_guard1 ∧
    Statements.knownMul_guard2 ∧
    Statements.knownMul_guard3 ∧
    Statements.knownMul_guard4 ∧
    Statements.knownMul_guardSwap1 ∧
    Statements.knownMul_guardSwap2 ∧
    Statements.knownMul_guardSwap3 ∧
    Statements.knownMul_guardSwap4 ∧
    Statements.knownMul_check1 ∧
    Statements.knownMul_check2 ∧
    Statements.knownMul_check3 ∧
    Statements.knownMul_check4 ∧
    Statements.ones_lit ∧
    Statements.ones_and ∧
    Statements.ones_or ∧
    Statements.ones_xor ∧
    Statements.ones_shr ∧
    Statements.ones_shl ∧
    Statements.ones_lt ∧
    Statements.ones_gt ∧
    Statements.ones_leq ∧
    Statements.ones_geq ∧
    Statements.ones_slt ∧
    Statements.ones_sgt ∧
    Statements.ones_eq ∧
    Statements.ones_iszero ∧
    Statements.ones_clz ∧
    Statements.ones_ite ∧
    Statements.ones_min ∧
    Statements.ones_max ∧
    Statements.ones_add ∧
    Statements.ones_mulPower ∧
    Statements.ones_zeroMul ∧
    Statements.ones_mulZero ∧
    Statements.ones_mul ∧
    Statements.low_lit ∧
    Statements.low_sub ∧
    Statements.low_max ∧
    Statements.high_lit ∧
    Statements.high_and ∧
    Statements.high_modZero ∧
    Statements.high_mod ∧
    Statements.high_div ∧
    Statements.high_zeroMul ∧
    Statements.high_mul ∧
    Statements.high_add ∧
    Statements.high_shr ∧
    Statements.structure_add ∧
    Statements.structure_mulZero ∧
    Statements.structure_mul ∧
    Statements.structure_divLit ∧
    Statements.structure_div ∧
    Statements.structure_modLit ∧
    Statements.structure_mod ∧
    Statements.structure_min ∧
    Statements.structure_max ∧
    Statements.structure_ite ∧
    Statements.hidden_orL ∧
    Statements.hidden_orR ∧
    Statements.hidden_or ∧
    Statements.hidden_and ∧
    Statements.hidden_shl ∧
    Statements.hidden_shr ∧
    Statements.hidden_mul ∧
    Statements.hidden_same ∧
    Statements.field_lit ∧
    Statements.field_or ∧
    Statements.field_andZero ∧
    Statements.field_and ∧
    Statements.field_mulZero ∧
    Statements.field_mul ∧
    Statements.field_shlZero ∧
    Statements.field_shl ∧
    Statements.field_here ∧
    Statements.interval_lit ∧
    Statements.interval_mod ∧
    Statements.interval_add ∧
    Statements.interval_subFrom ∧
    Statements.interval_sub ∧
    Statements.interval_sexKeep ∧
    Statements.interval_sex ∧
    Statements.meet_empty ∧
    Statements.meet_apart ∧
    Statements.meet_both ∧
    Statements.meet_gapAbove ∧
    Statements.meet_lowerPart ∧
    Statements.meet_gapBelow ∧
    Statements.meet_upperPart ∧
    Statements.meet_twoParts ∧
    Statements.moved_add ∧
    Statements.moved_sub ∧
    Statements.moved_not ∧
    Statements.fact_eqLit ∧
    Statements.fact_litEq ∧
    Statements.fact_atMost ∧
    Statements.fact_below ∧
    Statements.fact_atLeast ∧
    Statements.fact_above ∧
    Statements.chain_le ∧
    Statements.chain_lt :=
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
   eq_same,
   eq_zero,
   overflow_maxGeq,
   overflow_maxLt,
   overflow_ltAdd,
   overflow_addLt,
   overflow_ltSub,
   overflow_subLt,
   overflow_roundDown,
   overflow_roundDownMasked,
   overflow_roundDownMasked2,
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
   compare_maxSlt,
   sex_twice,
   sex_zero,
   mod_zero,
   mod_one,
   mod_szero,
   mod_sone,
   modSelf_mod,
   modSelf_smod,
   modSelf_zeroMod,
   modSelf_zeroSmod,
   modSelf_mulmodL,
   modSelf_mulmodR,
   modSelf_mulmodZero,
   modSelf_addmodL,
   modSelf_addmodR,
   modSelf_addmodZero,
   collect_andAnd,
   collect_addSubLit,
   collect_addSub,
   collect_subSubLit,
   collect_subSub,
   collect_litSubSub,
   collect_subLits,
   collect_subAdd,
   collect_addSubR,
   collect_addCancelR,
   collect_addCancelL,
   collect_subAddL,
   collect_subAddR,
   collect_subSubSelf,
   collect_xorCancel1,
   collect_xorCancel2,
   collect_xorCancel3,
   collect_xorCancel4,
   collect_orDup1,
   collect_orDup2,
   collect_andDup1,
   collect_andDup2,
   collect_orNot,
   collect_notOr,
   collect_xorNot,
   collect_notXor,
   collect_addNot,
   collect_notAdd,
   collect_mulAdd,
   collect_addAdd,
   collect_mulMul,
   collect_xorXor,
   sum_cancelL,
   sum_cancelR,
   addSub_subSubL,
   addSub_subSubR,
   addSub_addNot,
   addSub_subNot,
   addSub_addZero,
   addSub_zeroAdd,
   addSub_subSame,
   addSub_subZero,
   shiftOut_shl,
   shiftOut_shr,
   shiftOut_shrShr,
   shift_shlShl,
   shift_sarSar,
   shift_shlShrMore,
   shift_shlShrLess,
   shift_shrShlMore,
   shift_shrShlLess,
   shift_shlShr,
   shift_shrShl,
   shift_shrMul,
   shift_shlBy0,
   shift_shl0,
   shift_shrBy0,
   shift_shr0,
   shift_sarMax,
   shift_sarBy0,
   shift_sar0,
   xorNot_same,
   xorNot_zeroXor,
   xorNot_maxXor,
   xorNot_notNot,
   xorNot_notAdd,
   xorNot_notSub,
   xorNot_notXor,
   andOr_andOr1,
   andOr_andOr2,
   andOr_andSame,
   andOr_andNot,
   andOr_notAnd,
   andOr_zeroAnd,
   andOr_andZero,
   andOr_maxAnd,
   andOr_andMax,
   andOr_orAnd1,
   andOr_orAnd2,
   andOr_orSame,
   andOr_zeroOr,
   andOr_orZero,
   andOr_maxOr,
   andOr_orMax,
   mulDiv_maxSame,
   mulDiv_minSame,
   mulDiv_zeroMin,
   mulDiv_zeroMul,
   mulDiv_oneMul,
   mulDiv_maxMul,
   mulDiv_zeroDiv,
   mulDiv_divZero,
   mulDiv_divOne,
   mulDiv_zeroSdiv,
   mulDiv_sdivZero,
   mulDiv_sdivOne,
   mulDiv_divDivBig,
   mulDiv_divDiv,
   exp_zero,
   exp_one,
   exp_oneExp,
   exp_mulMod,
   exp_mod,
   exp_mulAnd,
   exp_and,
   exp_two,
   power_mod,
   power_div,
   bit_eq,
   bit_ltOnes,
   bit_ltLow,
   bit_onesLt,
   bit_lowLt,
   bit_and,
   bit_mask,
   bit_or,
   bit_shl,
   bit_shr,
   masked_fieldDiv,
   masked_fieldShr,
   masked_hiddenAnd,
   masked_hiddenShr,
   masked_hiddenShl,
   odd_mul,
   scale_div,
   knownMask_zero,
   knownMask_keep,
   knownCompare_above,
   knownCompare_below,
   order_gt,
   order_geq,
   order_ltZero,
   order_zeroLeq,
   order_leqMax,
   order_maxLt,
   order_ltSelf,
   order_leqSelf,
   order_litLt,
   order_litGeq,
   order_litLeq,
   order_litGt,
   bound_leqMaxL,
   bound_leqMaxR,
   bound_subLeq,
   bound_leqZero,
   bound_maxLitLt,
   bound_ltAdd,
   bound_leqAdd,
   bound_addLt,
   bound_addLeq,
   bound_ltSub,
   bound_leqSub,
   bound_subLt,
   propBit_ltOnes,
   propBit_onesLt,
   propBit_leqOnes,
   propBit_onesLeq,
   propBit_ltLow,
   propBit_lowLt,
   propBit_leqLow,
   propBit_lowLeq,
   propBit_eq,
   iteOrder_eqIteBoth,
   iteOrder_eqIteNone,
   iteOrder_eqIteThen,
   iteOrder_eqIteElse,
   iteOrder_ltIteBoth,
   iteOrder_ltIteNone,
   iteOrder_ltIteThen,
   iteOrder_ltIteElse,
   iteOrder_iteLtBoth,
   iteOrder_iteLtNone,
   iteOrder_iteLtThen,
   iteOrder_iteLtElse,
   iteOrder_leqIteBoth,
   iteOrder_leqIteNone,
   iteOrder_leqIteThen,
   iteOrder_leqIteElse,
   iteOrder_iteLeqBoth,
   iteOrder_iteLeqNone,
   iteOrder_iteLeqThen,
   iteOrder_iteLeqElse,
   iteOrder_eqThen,
   iteOrder_eqNotThen,
   iteOrder_eqElse,
   iteOrder_eqNotElse,
   iteOrder_ltBoolLt,
   iteOrder_ltBoolSlt,
   iteOrder_ltBoolEq,
   iteOrder_ltBoolIsZero,
   propEq_add,
   propEq_sub,
   propEq_xor,
   propEq_not,
   propEq_addAdd,
   propEq_notNot,
   propEq_oneEq,
   propEq_oneLt,
   propEq_oneIsZero,
   propEq_zeroIsZeroLt,
   propEq_zeroIsZeroSlt,
   propEq_zeroIsZeroEq,
   propEq_zeroIsZeroIsZero,
   propEq_zeroIsZero,
   propEq_zeroEq,
   propEq_zeroLt,
   propEq_zeroSub,
   propEq_zeroOr,
   propEq_selfAdd,
   propOdd_mul,
   propLogic_orNotAnd,
   propLogic_orAndNot,
   propLogic_leqOrZero,
   propLogic_zeroOrLeq,
   propLogic_leqOrGt,
   propLogic_notTrue,
   propLogic_notFalse,
   propLogic_notNot,
   propLogic_notGt,
   propLogic_notGeq,
   propLogic_notLt,
   propLogic_notLeq,
   propLogic_notAnd,
   propLogic_notOr,
   propLogic_notOneLt,
   propLogic_notOneSlt,
   propLogic_notOneEq,
   propLogic_notOneIsZero,
   propLogic_notZeroLt,
   propLogic_notZeroSlt,
   propLogic_notZeroEq,
   propLogic_notZeroIsZero,
   propLogic_falseAnd,
   propLogic_andFalse,
   propLogic_trueAnd,
   propLogic_andTrue,
   propLogic_trueOr,
   propLogic_orTrue,
   propLogic_orFalse,
   propLogic_falseOr,
   propLogic_andOrL,
   propLogic_andOrR,
   propLogic_orAndL,
   propLogic_orAndR,
   propLogic_implTrue,
   propLogic_trueImpl,
   propLogic_falseImpl,
   propLogic_implSelf,
   knownMul_guard1,
   knownMul_guard2,
   knownMul_guard3,
   knownMul_guard4,
   knownMul_guardSwap1,
   knownMul_guardSwap2,
   knownMul_guardSwap3,
   knownMul_guardSwap4,
   knownMul_check1,
   knownMul_check2,
   knownMul_check3,
   knownMul_check4,
   ones_lit,
   ones_and,
   ones_or,
   ones_xor,
   ones_shr,
   ones_shl,
   ones_lt,
   ones_gt,
   ones_leq,
   ones_geq,
   ones_slt,
   ones_sgt,
   ones_eq,
   ones_iszero,
   ones_clz,
   ones_ite,
   ones_min,
   ones_max,
   ones_add,
   ones_mulPower,
   ones_zeroMul,
   ones_mulZero,
   ones_mul,
   low_lit,
   low_sub,
   low_max,
   high_lit,
   high_and,
   high_modZero,
   high_mod,
   high_div,
   high_zeroMul,
   high_mul,
   high_add,
   high_shr,
   structure_add,
   structure_mulZero,
   structure_mul,
   structure_divLit,
   structure_div,
   structure_modLit,
   structure_mod,
   structure_min,
   structure_max,
   structure_ite,
   hidden_orL,
   hidden_orR,
   hidden_or,
   hidden_and,
   hidden_shl,
   hidden_shr,
   hidden_mul,
   hidden_same,
   field_lit,
   field_or,
   field_andZero,
   field_and,
   field_mulZero,
   field_mul,
   field_shlZero,
   field_shl,
   field_here,
   interval_lit,
   interval_mod,
   interval_add,
   interval_subFrom,
   interval_sub,
   interval_sexKeep,
   interval_sex,
   meet_empty,
   meet_apart,
   meet_both,
   meet_gapAbove,
   meet_lowerPart,
   meet_gapBelow,
   meet_upperPart,
   meet_twoParts,
   moved_add,
   moved_sub,
   moved_not,
   fact_eqLit,
   fact_litEq,
   fact_atMost,
   fact_below,
   fact_atLeast,
   fact_above,
   chain_le,
   chain_lt⟩

end Hevm.Rules

-- Generated from `schema` in src/EVM/SMT/AbstractLemmas.hs by test/scripts/lean-export.sh. Do not edit.
import Hevm.AbstractLemmas.Proofs

namespace Hevm.AbstractLemmas

set_option maxRecDepth 8192 in
theorem all_proven :
    Statements.comm ∧
    Statements.identity1 ∧
    Statements.identity2 ∧
    Statements.identity3 ∧
    Statements.identity4 ∧
    Statements.divMulLink ∧
    Statements.mulMono ∧
    Statements.divMono ∧
    Statements.divisorMono ∧
    Statements.mulDivBound1 ∧
    Statements.mulDivBound2 ∧
    Statements.mulDivExactL ∧
    Statements.mulDivExactR ∧
    Statements.divModEuclid ∧
    Statements.mulModCollapse1 ∧
    Statements.mulModCollapse2 ∧
    Statements.mulModCollapse3 ∧
    Statements.mulModMax ∧
    Statements.quotMulMod1 ∧
    Statements.quotMulMod2 ∧
    Statements.quotMulModSwap1 ∧
    Statements.quotMulModSwap2 ∧
    Statements.quotSubMulMod1 ∧
    Statements.quotSubMulMod2 ∧
    Statements.quotSubMulModSwap1 ∧
    Statements.quotSubMulModSwap2 ∧
    Statements.divBound ∧
    Statements.productBound ∧
    Statements.roundTrip ∧
    Statements.constMulMono ∧
    Statements.constCancel ∧
    Statements.nestedDiv ∧
    Statements.fracReduce ∧
    Statements.ceilDivCancel ∧
    Statements.ceilFracReduce ∧
    Statements.remBound1 ∧
    Statements.remBound2 ∧
    Statements.constDivBound1 ∧
    Statements.constDivBound2 ∧
    Statements.telescope ∧
    Statements.divStep1 ∧
    Statements.divStep2 ∧
    Statements.remCancel :=
  ⟨comm,
   identity1,
   identity2,
   identity3,
   identity4,
   divMulLink,
   mulMono,
   divMono,
   divisorMono,
   mulDivBound1,
   mulDivBound2,
   mulDivExactL,
   mulDivExactR,
   divModEuclid,
   mulModCollapse1,
   mulModCollapse2,
   mulModCollapse3,
   mulModMax,
   quotMulMod1,
   quotMulMod2,
   quotMulModSwap1,
   quotMulModSwap2,
   quotSubMulMod1,
   quotSubMulMod2,
   quotSubMulModSwap1,
   quotSubMulModSwap2,
   divBound,
   productBound,
   roundTrip,
   constMulMono,
   constCancel,
   nestedDiv,
   fracReduce,
   ceilDivCancel,
   ceilFracReduce,
   remBound1,
   remBound2,
   constDivBound1,
   constDivBound2,
   telescope,
   divStep1,
   divStep2,
   remCancel⟩

end Hevm.AbstractLemmas

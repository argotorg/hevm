-- Generated from `tables` and `propTables` in src/EVM/Rules.hs by test/scripts/lean-export.sh. Do not edit.
import Hevm.Word

namespace Hevm.Rules.Statements

def iszero_not3 : Prop := ∀ (a : Word),
  ((iszero (iszero (iszero a))) = (iszero a))

def iszero_not2Lt : Prop := ∀ (a b : Word),
  ((iszero (iszero (lt a b))) = (lt a b))

def iszero_not2Eq : Prop := ∀ (a b : Word),
  ((iszero (iszero (eq a b))) = (eq a b))

def iszero_not2 : Prop := ∀ (a : Word),
  ((iszero (iszero a)) = (lt 0 a))

def iszero_xor : Prop := ∀ (a b : Word),
  ((iszero (xor a b)) = (eq a b))

def iszero_sub : Prop := ∀ (a b : Word),
  ((iszero (sub a b)) = (eq a b))

def iszero_or : Prop := ∀ (a b : Word),
  ((iszero (or a b)) = (and (iszero a) (iszero b)))

def iszero_addLit : Prop := ∀ (k a : Word),
  ((iszero (add k a)) = (eq (sub 0 k) a))

def iszero_not : Prop := ∀ (a : Word),
  ((iszero (not a)) = (eq 115792089237316195423570985008687907853269984665640564039457584007913129639935 a))

def iszero_mulOdd : Prop := ∀ (k a : Word),
  (mod k 2) = 1 →
  ((iszero (mul k a)) = (iszero a))

def ite_false : Prop := ∀ (a b : Word),
  ((ite 0 a b) = b)

def ite_true : Prop := ∀ (k a b : Word),
  k ≠ 0 →
  ((ite k a b) = a)

def ite_same : Prop := ∀ (c a : Word),
  ((ite c a a) = a)

def ite_iszero : Prop := ∀ (c a b : Word),
  ((ite (iszero c) a b) = (ite c b a))

def ite_zeroOne : Prop := ∀ (c : Word),
  ((ite c 0 1) = (iszero c))

def ite_oneZero : Prop := ∀ (c : Word),
  ((ite c 1 0) = (iszero (iszero c)))

def ite_nestThen : Prop := ∀ (c a b d : Word),
  ((ite c (ite c a b) d) = (ite c a d))

def ite_nestElse : Prop := ∀ (c a b d : Word),
  ((ite c a (ite c b d)) = (ite c a d))

def ite_thenIsZero : Prop := ∀ (c a : Word),
  ((ite c (iszero c) a) = (ite c 0 a))

def ite_elseIsZero : Prop := ∀ (c a : Word),
  ((ite c a (iszero c)) = (ite c a 1))

def ite_elseCond : Prop := ∀ (c a : Word),
  ((ite c a c) = (ite c a 0))

def eqLit_add : Prop := ∀ (k l a : Word),
  ((eq k (add l a)) = (eq (sub k l) a))

def eqLit_sub : Prop := ∀ (k l a : Word),
  ((eq k (sub l a)) = (eq (sub l k) a))

def eqLit_xor : Prop := ∀ (k l a : Word),
  ((eq k (xor l a)) = (eq (xor k l) a))

def eqLit_not : Prop := ∀ (k a : Word),
  ((eq k (not a)) = (eq (not k) a))

def eq_addAdd : Prop := ∀ (k a l b : Word),
  ((eq (add k a) (add l b)) = (eq (add (sub k l) a) b))

def eq_notNot : Prop := ∀ (a b : Word),
  ((eq (not a) (not b)) = (eq a b))

def eq_addLeft : Prop := ∀ (a b : Word),
  ((eq a (add a b)) = (iszero b))

def eq_addRight : Prop := ∀ (a b : Word),
  ((eq a (add b a)) = (iszero b))

def eq_subLeft : Prop := ∀ (a b : Word),
  ((eq a (sub a b)) = (iszero b))

def eq_litSame : Prop := ∀ (k : Word),
  ((eq k k) = 1)

def eq_litDiffer : Prop := ∀ (k l : Word),
  k ≠ l →
  ((eq k l) = 0)

def eq_zeroSub : Prop := ∀ (a b : Word),
  ((eq 0 (sub a b)) = (eq a b))

def eq_zeroXor : Prop := ∀ (a b : Word),
  ((eq 0 (xor a b)) = (eq a b))

def eq_leftAdd : Prop := ∀ (a b : Word),
  ((eq (add a b) a) = (iszero b))

def eq_rightAdd : Prop := ∀ (b a : Word),
  ((eq (add b a) a) = (iszero b))

def eq_leftSub : Prop := ∀ (a b : Word),
  ((eq (sub a b) a) = (iszero b))

def eq_same : Prop := ∀ (a : Word),
  ((eq a a) = 1)

def eq_zero : Prop := ∀ (a : Word),
  ((eq 0 a) = (iszero a))

def overflow_maxGeq : Prop := ∀ (k a l : Word),
  l ≤ k →
  ((lt (umax k a) l) = 0)

def overflow_maxLt : Prop := ∀ (k a l : Word),
  k < l →
  ((lt (umax k a) l) = (lt a l))

def overflow_ltAdd : Prop := ∀ (a k : Word),
  k ≠ 0 →
  ((lt a (add k a)) = (lt a (sub 0 k)))

def overflow_addLt : Prop := ∀ (k a : Word),
  k ≠ 0 →
  ((lt (add k a) a) = (lt (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) a))

def overflow_ltSub : Prop := ∀ (a k : Word),
  k ≠ 0 →
  ((lt a (sub a k)) = (lt a k))

def overflow_subLt : Prop := ∀ (a k : Word),
  k ≠ 0 →
  ((lt (sub a k) a) = (iszero (lt a k)))

def overflow_roundDown : Prop := ∀ (a b : Word),
  ((lt a (sub a (mod a b))) = 0)

def overflow_roundDownMasked : Prop := ∀ (k a b : Word),
  (and k (add k 1)) = 0 →
  ((lt (and k a) (and k (sub a (mod (and k a) b)))) = 0)

def overflow_roundDownMasked2 : Prop := ∀ (k a b : Word),
  (and k (add k 1)) = 0 →
  ((lt (and k a) (and k (sub (and k a) (mod (and k a) b)))) = 0)

def ltSelf_lt : Prop := ∀ (a : Word),
  ((lt a a) = 0)

def ltSelf_slt : Prop := ∀ (a : Word),
  ((slt a a) = 0)

def ltSelf_gt : Prop := ∀ (a b : Word),
  ((gt a b) = (lt b a))

def ltSelf_geq : Prop := ∀ (a b : Word),
  ((geq a b) = (iszero (lt a b)))

def ltSelf_leq : Prop := ∀ (a b : Word),
  ((leq a b) = (iszero (lt b a)))

def ltSelf_sgt : Prop := ∀ (a b : Word),
  ((sgt a b) = (slt b a))

def compare_ltZero : Prop := ∀ (a : Word),
  ((lt a 0) = 0)

def compare_maxLt : Prop := ∀ (a : Word),
  ((lt 115792089237316195423570985008687907853269984665640564039457584007913129639935 a) = 0)

def compare_ltOne : Prop := ∀ (a : Word),
  ((lt a 1) = (iszero a))

def compare_sltMin : Prop := ∀ (a : Word),
  ((slt a 57896044618658097711785492504343953926634992332820282019728792003956564819968) = 0)

def compare_maxSlt : Prop := ∀ (a : Word),
  ((slt 57896044618658097711785492504343953926634992332820282019728792003956564819967 a) = 0)

def sex_twice : Prop := ∀ (a b : Word),
  ((sex a (sex a b)) = (sex a b))

def sex_zero : Prop := ∀ (a : Word),
  ((sex a 0) = 0)

def mod_zero : Prop := ∀ (a : Word),
  ((mod a 0) = 0)

def mod_one : Prop := ∀ (a : Word),
  ((mod a 1) = 0)

def mod_szero : Prop := ∀ (a : Word),
  ((smod a 0) = 0)

def mod_sone : Prop := ∀ (a : Word),
  ((smod a 1) = 0)

def modSelf_mod : Prop := ∀ (a : Word),
  ((mod a a) = 0)

def modSelf_smod : Prop := ∀ (a : Word),
  ((smod a a) = 0)

def modSelf_zeroMod : Prop := ∀ (a : Word),
  ((mod 0 a) = 0)

def modSelf_zeroSmod : Prop := ∀ (a : Word),
  ((smod 0 a) = 0)

def modSelf_mulmodL : Prop := ∀ (a b : Word),
  ((mulmod 0 a b) = 0)

def modSelf_mulmodR : Prop := ∀ (a b : Word),
  ((mulmod a 0 b) = 0)

def modSelf_mulmodZero : Prop := ∀ (a b : Word),
  ((mulmod a b 0) = 0)

def modSelf_addmodL : Prop := ∀ (a b : Word),
  ((addmod 0 a b) = (mod a b))

def modSelf_addmodR : Prop := ∀ (a b : Word),
  ((addmod a 0 b) = (mod a b))

def modSelf_addmodZero : Prop := ∀ (a b : Word),
  ((addmod a b 0) = 0)

def collect_andAnd : Prop := ∀ (k l a : Word),
  ((and k (and l a)) = (and (and k l) a))

def collect_addSubLit : Prop := ∀ (k l a : Word),
  ((add k (sub l a)) = (sub (add k l) a))

def collect_addSub : Prop := ∀ (k a l : Word),
  ((add k (sub a l)) = (add (sub k l) a))

def collect_subSubLit : Prop := ∀ (k l a : Word),
  ((sub k (sub l a)) = (add (sub k l) a))

def collect_subSub : Prop := ∀ (k a l : Word),
  ((sub k (sub a l)) = (sub (add k l) a))

def collect_litSubSub : Prop := ∀ (k a l : Word),
  ((sub (sub k a) l) = (sub (sub k l) a))

def collect_subLits : Prop := ∀ (a k l : Word),
  ((sub (sub a k) l) = (sub a (add k l)))

def collect_subAdd : Prop := ∀ (k l a : Word),
  ((sub k (add l a)) = (sub (sub k l) a))

def collect_addSubR : Prop := ∀ (k a l : Word),
  ((sub (add k a) l) = (add (sub k l) a))

def collect_addCancelR : Prop := ∀ (a b : Word),
  ((add a (sub b a)) = b)

def collect_addCancelL : Prop := ∀ (b a : Word),
  ((add (sub b a) a) = b)

def collect_subAddL : Prop := ∀ (a b : Word),
  ((sub a (add a b)) = (sub 0 b))

def collect_subAddR : Prop := ∀ (a b : Word),
  ((sub a (add b a)) = (sub 0 b))

def collect_subSubSelf : Prop := ∀ (a b : Word),
  ((sub a (sub a b)) = b)

def collect_xorCancel1 : Prop := ∀ (a b : Word),
  ((xor a (xor a b)) = b)

def collect_xorCancel2 : Prop := ∀ (a b : Word),
  ((xor a (xor b a)) = b)

def collect_xorCancel3 : Prop := ∀ (a b : Word),
  ((xor (xor a b) a) = b)

def collect_xorCancel4 : Prop := ∀ (b a : Word),
  ((xor (xor b a) a) = b)

def collect_orDup1 : Prop := ∀ (a b : Word),
  ((or a (or a b)) = (or a b))

def collect_orDup2 : Prop := ∀ (a b : Word),
  ((or a (or b a)) = (or b a))

def collect_andDup1 : Prop := ∀ (a b : Word),
  ((and a (and a b)) = (and a b))

def collect_andDup2 : Prop := ∀ (a b : Word),
  ((and a (and b a)) = (and b a))

def collect_orNot : Prop := ∀ (a : Word),
  ((or a (not a)) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def collect_notOr : Prop := ∀ (a : Word),
  ((or (not a) a) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def collect_xorNot : Prop := ∀ (a : Word),
  ((xor a (not a)) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def collect_notXor : Prop := ∀ (a : Word),
  ((xor (not a) a) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def collect_addNot : Prop := ∀ (a : Word),
  ((add a (not a)) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def collect_notAdd : Prop := ∀ (a : Word),
  ((add (not a) a) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def collect_mulAdd : Prop := ∀ (k l a : Word),
  ((mul k (add l a)) = (add (mul k l) (mul k a)))

def collect_addAdd : Prop := ∀ (k l a : Word),
  ((add k (add l a)) = (add (add k l) a))

def collect_mulMul : Prop := ∀ (k l a : Word),
  ((mul k (mul l a)) = (mul (mul k l) a))

def collect_xorXor : Prop := ∀ (k l a : Word),
  ((xor k (xor l a)) = (xor (xor k l) a))

def sum_cancelL : Prop := ∀ (a b : Word),
  ((sub (add a b) a) = b)

def sum_cancelR : Prop := ∀ (b a : Word),
  ((sub (add b a) a) = b)

def addSub_subSubL : Prop := ∀ (a b c : Word),
  ((sub (sub a b) c) = (sub a (add b c)))

def addSub_subSubR : Prop := ∀ (a b c : Word),
  ((sub a (sub b c)) = (add (sub a b) c))

def addSub_addNot : Prop := ∀ (k a : Word),
  ((add k (not a)) = (sub (sub k 1) a))

def addSub_subNot : Prop := ∀ (k a : Word),
  ((sub k (not a)) = (add (add k 1) a))

def addSub_addZero : Prop := ∀ (a : Word),
  ((add a 0) = a)

def addSub_zeroAdd : Prop := ∀ (a : Word),
  ((add 0 a) = a)

def addSub_subSame : Prop := ∀ (a : Word),
  ((sub a a) = 0)

def addSub_subZero : Prop := ∀ (a : Word),
  ((sub a 0) = a)

def shiftOut_shl : Prop := ∀ (k a : Word),
  256 ≤ k →
  ((shl k a) = 0)

def shiftOut_shr : Prop := ∀ (k a : Word),
  256 ≤ k →
  ((shr k a) = 0)

def shiftOut_shrShr : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  (add k l) < 256 →
  ((shr k (shr l a)) = (shr (add k l) a))

def shift_shlShl : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  (add k l) < 256 →
  ((shl k (shl l a)) = (shl (add k l) a))

def shift_sarSar : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  ((sar k (sar l a)) = (sar (umin 255 (add k l)) a))

def shift_shlShrMore : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  l < k →
  ((shl k (shr l a)) = (and (shl k 115792089237316195423570985008687907853269984665640564039457584007913129639935) (shl (sub k l) a)))

def shift_shlShrLess : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  k < l →
  ((shl k (shr l a)) = (and (shl k 115792089237316195423570985008687907853269984665640564039457584007913129639935) (shr (sub l k) a)))

def shift_shrShlMore : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  l < k →
  ((shr k (shl l a)) = (and (shr k 115792089237316195423570985008687907853269984665640564039457584007913129639935) (shr (sub k l) a)))

def shift_shrShlLess : Prop := ∀ (k l a : Word),
  k < 256 →
  l < 256 →
  k < l →
  ((shr k (shl l a)) = (and (shr k 115792089237316195423570985008687907853269984665640564039457584007913129639935) (shl (sub l k) a)))

def shift_shlShr : Prop := ∀ (k a : Word),
  k < 256 →
  ((shl k (shr k a)) = (and (shl k 115792089237316195423570985008687907853269984665640564039457584007913129639935) a))

def shift_shrShl : Prop := ∀ (k a : Word),
  k < 256 →
  ((shr k (shl k a)) = (and (shr k 115792089237316195423570985008687907853269984665640564039457584007913129639935) a))

def shift_shrMul : Prop := ∀ (k l a : Word),
  k < 256 →
  l = (shl k 1) →
  ((shr k (mul l a)) = (and (shr k 115792089237316195423570985008687907853269984665640564039457584007913129639935) a))

def shift_shlBy0 : Prop := ∀ (a : Word),
  ((shl 0 a) = a)

def shift_shl0 : Prop := ∀ (a : Word),
  ((shl a 0) = 0)

def shift_shrBy0 : Prop := ∀ (a : Word),
  ((shr 0 a) = a)

def shift_shr0 : Prop := ∀ (a : Word),
  ((shr a 0) = 0)

def shift_sarMax : Prop := ∀ (a : Word),
  ((sar a 115792089237316195423570985008687907853269984665640564039457584007913129639935) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def shift_sarBy0 : Prop := ∀ (a : Word),
  ((sar 0 a) = a)

def shift_sar0 : Prop := ∀ (a : Word),
  ((sar a 0) = 0)

def xorNot_same : Prop := ∀ (a : Word),
  ((xor a a) = 0)

def xorNot_zeroXor : Prop := ∀ (a : Word),
  ((xor 0 a) = a)

def xorNot_maxXor : Prop := ∀ (a : Word),
  ((xor 115792089237316195423570985008687907853269984665640564039457584007913129639935 a) = (not a))

def xorNot_notNot : Prop := ∀ (a : Word),
  ((not (not a)) = a)

def xorNot_notAdd : Prop := ∀ (k a : Word),
  ((not (add k a)) = (sub (not k) a))

def xorNot_notSub : Prop := ∀ (k a : Word),
  ((not (sub k a)) = (add (not k) a))

def xorNot_notXor : Prop := ∀ (k a : Word),
  ((not (xor k a)) = (xor (not k) a))

def andOr_andOr1 : Prop := ∀ (a b : Word),
  ((and a (or a b)) = a)

def andOr_andOr2 : Prop := ∀ (a b : Word),
  ((and a (or b a)) = a)

def andOr_andSame : Prop := ∀ (a : Word),
  ((and a a) = a)

def andOr_andNot : Prop := ∀ (a : Word),
  ((and a (not a)) = 0)

def andOr_notAnd : Prop := ∀ (a : Word),
  ((and (not a) a) = 0)

def andOr_zeroAnd : Prop := ∀ (a : Word),
  ((and 0 a) = 0)

def andOr_andZero : Prop := ∀ (a : Word),
  ((and a 0) = 0)

def andOr_maxAnd : Prop := ∀ (a : Word),
  ((and 115792089237316195423570985008687907853269984665640564039457584007913129639935 a) = a)

def andOr_andMax : Prop := ∀ (a : Word),
  ((and a 115792089237316195423570985008687907853269984665640564039457584007913129639935) = a)

def andOr_orAnd1 : Prop := ∀ (a b : Word),
  ((or a (and a b)) = a)

def andOr_orAnd2 : Prop := ∀ (a b : Word),
  ((or a (and b a)) = a)

def andOr_orSame : Prop := ∀ (a : Word),
  ((or a a) = a)

def andOr_zeroOr : Prop := ∀ (a : Word),
  ((or 0 a) = a)

def andOr_orZero : Prop := ∀ (a : Word),
  ((or a 0) = a)

def andOr_maxOr : Prop := ∀ (a : Word),
  ((or 115792089237316195423570985008687907853269984665640564039457584007913129639935 a) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def andOr_orMax : Prop := ∀ (a : Word),
  ((or a 115792089237316195423570985008687907853269984665640564039457584007913129639935) = 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def mulDiv_maxSame : Prop := ∀ (a : Word),
  ((umax a a) = a)

def mulDiv_minSame : Prop := ∀ (a : Word),
  ((umin a a) = a)

def mulDiv_zeroMin : Prop := ∀ (a : Word),
  ((umin 0 a) = 0)

def mulDiv_zeroMul : Prop := ∀ (a : Word),
  ((mul 0 a) = 0)

def mulDiv_oneMul : Prop := ∀ (a : Word),
  ((mul 1 a) = a)

def mulDiv_maxMul : Prop := ∀ (a : Word),
  ((mul 115792089237316195423570985008687907853269984665640564039457584007913129639935 a) = (sub 0 a))

def mulDiv_zeroDiv : Prop := ∀ (a : Word),
  ((div 0 a) = 0)

def mulDiv_divZero : Prop := ∀ (a : Word),
  ((div a 0) = 0)

def mulDiv_divOne : Prop := ∀ (a : Word),
  ((div a 1) = a)

def mulDiv_zeroSdiv : Prop := ∀ (a : Word),
  ((sdiv 0 a) = 0)

def mulDiv_sdivZero : Prop := ∀ (a : Word),
  ((sdiv a 0) = 0)

def mulDiv_sdivOne : Prop := ∀ (a : Word),
  ((sdiv a 1) = a)

def mulDiv_divDivBig : Prop := ∀ (a k l : Word),
  l ≠ 0 →
  (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 l) < k →
  ((div (div a k) l) = 0)

def mulDiv_divDiv : Prop := ∀ (a k l : Word),
  k ≠ 0 →
  l ≠ 0 →
  k ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 l) →
  ((div (div a k) l) = (div a (mul k l)))

def exp_zero : Prop := ∀ (a : Word),
  ((exp a 0) = 1)

def exp_one : Prop := ∀ (a : Word),
  ((exp a 1) = a)

def exp_oneExp : Prop := ∀ (a : Word),
  ((exp 1 a) = 1)

def exp_mulMod : Prop := ∀ (k a l : Word),
  k ≠ 0 →
  (mul k l) ≤ 32 →
  l < (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) →
  ((exp 256 (mul k (mod a l))) = (shl (mul 8 (mul k (mod a l))) 1))

def exp_mod : Prop := ∀ (a : Word),
  ((exp 256 (mod a 32)) = (shl (mul 8 (mod a 32)) 1))

def exp_mulAnd : Prop := ∀ (k l a : Word),
  k < 32 →
  l < 32 →
  (mul k l) < 32 →
  ((exp 256 (mul k (and l a))) = (shl (mul 8 (mul k (and l a))) 1))

def exp_and : Prop := ∀ (l a : Word),
  l < 32 →
  ((exp 256 (and l a)) = (shl (mul 8 (and l a)) 1))

def exp_two : Prop := ∀ (a : Word),
  ((exp 2 a) = (shl a 1))

def power_mod : Prop := ∀ (a k : Word),
  1 < k →
  (and k (sub k 1)) = 0 →
  ((mod a k) = (and (sub k 1) a))

def power_div : Prop := ∀ (a k : Word),
  1 < k →
  (and k (sub k 1)) = 0 →
  ((div a k) = (shr (sub 255 (clz k)) a))

def bit_eq : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (and k (not aOnes)) ≠ 0 →
  ((eq k a) = 0)

def bit_ltOnes : Prop := ∀ (a k aOnes : Word),
  Ones a aOnes →
  aOnes < k →
  ((lt a k) = 1)

def bit_ltLow : Prop := ∀ (a k aLow : Word),
  Low a aLow →
  k ≤ aLow →
  ((lt a k) = 0)

def bit_onesLt : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  aOnes ≤ k →
  ((lt k a) = 0)

def bit_lowLt : Prop := ∀ (k a aLow : Word),
  Low a aLow →
  k < aLow →
  ((lt k a) = 1)

def bit_and : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  (and aOnes bOnes) = 0 →
  ((and a b) = 0)

def bit_mask : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (and aOnes k) = aOnes →
  ((and k a) = a)

def bit_or : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (and aOnes k) = aOnes →
  ((or k a) = k)

def bit_shl : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (shl k aOnes) = 0 →
  ((shl k a) = 0)

def bit_shr : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (shr k aOnes) = 0 →
  ((shr k a) = 0)

def masked_fieldDiv : Prop := ∀ (m a l aNew : Word),
  l ≠ 0 →
  (and l (sub l 1)) = 0 →
  (and m (shr (sub 255 (clz l)) a)) = aNew →
  ((and m (div a l)) = aNew)

def masked_fieldShr : Prop := ∀ (m k a aNew : Word),
  (and m (shr k a)) = aNew →
  ((and m (shr k a)) = aNew)

def masked_hiddenAnd : Prop := ∀ (m a aNew : Word),
  (and m a) = (and m aNew) →
  ((and m a) = (and m aNew))

def masked_hiddenShr : Prop := ∀ (k a aNew : Word),
  k < 256 →
  (and (shl k 115792089237316195423570985008687907853269984665640564039457584007913129639935) a) = (and (shl k 115792089237316195423570985008687907853269984665640564039457584007913129639935) aNew) →
  ((shr k a) = (shr k aNew))

def masked_hiddenShl : Prop := ∀ (k a aNew : Word),
  k < 256 →
  (and (shr k 115792089237316195423570985008687907853269984665640564039457584007913129639935) a) = (and (shr k 115792089237316195423570985008687907853269984665640564039457584007913129639935) aNew) →
  ((shl k a) = (shl k aNew))

def odd_mul : Prop := ∀ (k l a m : Word),
  (mul l m) = 1 →
  ((eq k (mul l a)) = (eq (mul k m) a))

def scale_div : Prop := ∀ (k a l m aHigh : Word),
  High a aHigh →
  1 < m →
  (mod k m) = 0 →
  (mod l m) = 0 →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) →
  ((div (mul k a) l) = (div (mul (div k m) a) (div l m)))

def knownMask_zero : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  (and k (shr (clz aHigh) 115792089237316195423570985008687907853269984665640564039457584007913129639935)) = 0 →
  ((and k a) = 0)

def knownMask_keep : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  (and (shr (clz aHigh) 115792089237316195423570985008687907853269984665640564039457584007913129639935) (not k)) = 0 →
  ((and k a) = a)

def knownCompare_above : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  aHigh ≤ k →
  ((lt k a) = 0)

def knownCompare_below : Prop := ∀ (a k aHigh : Word),
  High a aHigh →
  aHigh < k →
  ((lt a k) = 1)

def order_gt : Prop := ∀ (a b : Word),
  ((a > b) ↔ (b < a))

def order_geq : Prop := ∀ (a b : Word),
  ((a ≥ b) ↔ (b ≤ a))

def order_ltZero : Prop := ∀ (a : Word),
  ((a < 0) ↔ False)

def order_zeroLeq : Prop := ∀ (a : Word),
  ((0 ≤ a) ↔ True)

def order_leqMax : Prop := ∀ (a : Word),
  ((a ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935) ↔ True)

def order_maxLt : Prop := ∀ (a : Word),
  ((115792089237316195423570985008687907853269984665640564039457584007913129639935 < a) ↔ False)

def order_ltSelf : Prop := ∀ (a : Word),
  ((a < a) ↔ False)

def order_leqSelf : Prop := ∀ (a : Word),
  ((a ≤ a) ↔ True)

def order_litLt : Prop := ∀ (k l : Word),
  k < l →
  ((k < l) ↔ True)

def order_litGeq : Prop := ∀ (k l : Word),
  l ≤ k →
  ((k < l) ↔ False)

def order_litLeq : Prop := ∀ (k l : Word),
  k ≤ l →
  ((k ≤ l) ↔ True)

def order_litGt : Prop := ∀ (k l : Word),
  l < k →
  ((k ≤ l) ↔ False)

def bound_leqMaxL : Prop := ∀ (a b : Word),
  ((a ≤ (umax a b)) ↔ True)

def bound_leqMaxR : Prop := ∀ (a b : Word),
  ((a ≤ (umax b a)) ↔ True)

def bound_subLeq : Prop := ∀ (a b : Word),
  (((sub a b) ≤ a) ↔ (b ≤ a))

def bound_leqZero : Prop := ∀ (a : Word),
  ((a ≤ 0) ↔ (0 = a))

def bound_maxLitLt : Prop := ∀ (k a l : Word),
  k < l →
  (((umax k a) < l) ↔ (a < l))

def bound_ltAdd : Prop := ∀ (a k : Word),
  k ≠ 0 →
  ((a < (add k a)) ↔ (a < (sub 0 k)))

def bound_leqAdd : Prop := ∀ (a k : Word),
  ((a ≤ (add k a)) ↔ (a ≤ (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 k)))

def bound_addLt : Prop := ∀ (k a : Word),
  k ≠ 0 →
  (((add k a) < a) ↔ ((sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) < a))

def bound_addLeq : Prop := ∀ (k a : Word),
  k ≠ 0 →
  (((add k a) ≤ a) ↔ ((sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) < a))

def bound_ltSub : Prop := ∀ (a k : Word),
  k ≠ 0 →
  ((a < (sub a k)) ↔ (a < k))

def bound_leqSub : Prop := ∀ (a k : Word),
  k ≠ 0 →
  ((a ≤ (sub a k)) ↔ (a < k))

def bound_subLt : Prop := ∀ (a k : Word),
  k ≠ 0 →
  (((sub a k) < a) ↔ (k ≤ a))

def propBit_ltOnes : Prop := ∀ (a k aOnes : Word),
  Ones a aOnes →
  aOnes < k →
  ((a < k) ↔ True)

def propBit_onesLt : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  aOnes ≤ k →
  ((k < a) ↔ False)

def propBit_leqOnes : Prop := ∀ (a k aOnes : Word),
  Ones a aOnes →
  aOnes ≤ k →
  ((a ≤ k) ↔ True)

def propBit_onesLeq : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  aOnes < k →
  ((k ≤ a) ↔ False)

def propBit_ltLow : Prop := ∀ (a k aLow : Word),
  Low a aLow →
  k ≤ aLow →
  ((a < k) ↔ False)

def propBit_lowLt : Prop := ∀ (k a aLow : Word),
  Low a aLow →
  k < aLow →
  ((k < a) ↔ True)

def propBit_leqLow : Prop := ∀ (a k aLow : Word),
  Low a aLow →
  k < aLow →
  ((a ≤ k) ↔ False)

def propBit_lowLeq : Prop := ∀ (k a aLow : Word),
  Low a aLow →
  k ≤ aLow →
  ((k ≤ a) ↔ True)

def propBit_eq : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (and k (not aOnes)) ≠ 0 →
  ((k = a) ↔ False)

def iteOrder_eqIteBoth : Prop := ∀ (k c l m : Word),
  k = l →
  k = m →
  ((k = (ite c l m)) ↔ True)

def iteOrder_eqIteNone : Prop := ∀ (k c l m : Word),
  k ≠ l →
  k ≠ m →
  ((k = (ite c l m)) ↔ False)

def iteOrder_eqIteThen : Prop := ∀ (k c l m : Word),
  k = l →
  k ≠ m →
  ((k = (ite c l m)) ↔ (¬(0 = c)))

def iteOrder_eqIteElse : Prop := ∀ (k c l m : Word),
  k ≠ l →
  k = m →
  ((k = (ite c l m)) ↔ (0 = c))

def iteOrder_ltIteBoth : Prop := ∀ (k c l m : Word),
  k < l →
  k < m →
  ((k < (ite c l m)) ↔ True)

def iteOrder_ltIteNone : Prop := ∀ (k c l m : Word),
  l ≤ k →
  m ≤ k →
  ((k < (ite c l m)) ↔ False)

def iteOrder_ltIteThen : Prop := ∀ (k c l m : Word),
  k < l →
  m ≤ k →
  ((k < (ite c l m)) ↔ (¬(0 = c)))

def iteOrder_ltIteElse : Prop := ∀ (k c l m : Word),
  l ≤ k →
  k < m →
  ((k < (ite c l m)) ↔ (0 = c))

def iteOrder_iteLtBoth : Prop := ∀ (c l m k : Word),
  l < k →
  m < k →
  (((ite c l m) < k) ↔ True)

def iteOrder_iteLtNone : Prop := ∀ (c l m k : Word),
  k ≤ l →
  k ≤ m →
  (((ite c l m) < k) ↔ False)

def iteOrder_iteLtThen : Prop := ∀ (c l m k : Word),
  l < k →
  k ≤ m →
  (((ite c l m) < k) ↔ (¬(0 = c)))

def iteOrder_iteLtElse : Prop := ∀ (c l m k : Word),
  k ≤ l →
  m < k →
  (((ite c l m) < k) ↔ (0 = c))

def iteOrder_leqIteBoth : Prop := ∀ (k c l m : Word),
  k ≤ l →
  k ≤ m →
  ((k ≤ (ite c l m)) ↔ True)

def iteOrder_leqIteNone : Prop := ∀ (k c l m : Word),
  l < k →
  m < k →
  ((k ≤ (ite c l m)) ↔ False)

def iteOrder_leqIteThen : Prop := ∀ (k c l m : Word),
  k ≤ l →
  m < k →
  ((k ≤ (ite c l m)) ↔ (¬(0 = c)))

def iteOrder_leqIteElse : Prop := ∀ (k c l m : Word),
  l < k →
  k ≤ m →
  ((k ≤ (ite c l m)) ↔ (0 = c))

def iteOrder_iteLeqBoth : Prop := ∀ (c l m k : Word),
  l ≤ k →
  m ≤ k →
  (((ite c l m) ≤ k) ↔ True)

def iteOrder_iteLeqNone : Prop := ∀ (c l m k : Word),
  k < l →
  k < m →
  (((ite c l m) ≤ k) ↔ False)

def iteOrder_iteLeqThen : Prop := ∀ (c l m k : Word),
  l ≤ k →
  k < m →
  (((ite c l m) ≤ k) ↔ (¬(0 = c)))

def iteOrder_iteLeqElse : Prop := ∀ (c l m k : Word),
  k < l →
  m ≤ k →
  (((ite c l m) ≤ k) ↔ (0 = c))

def iteOrder_eqThen : Prop := ∀ (k c a : Word),
  ((k = (ite c k a)) ↔ ((¬(0 = c)) ∨ (k = a)))

def iteOrder_eqNotThen : Prop := ∀ (k c l a : Word),
  l ≠ k →
  ((k = (ite c l a)) ↔ ((0 = c) ∧ (k = a)))

def iteOrder_eqElse : Prop := ∀ (k c a : Word),
  ((k = (ite c a k)) ↔ ((0 = c) ∨ (k = a)))

def iteOrder_eqNotElse : Prop := ∀ (k c a l : Word),
  l ≠ k →
  ((k = (ite c a l)) ↔ ((¬(0 = c)) ∧ (k = a)))

def iteOrder_ltBoolLt : Prop := ∀ (a b : Word),
  ((0 < (lt a b)) ↔ (1 = (lt a b)))

def iteOrder_ltBoolSlt : Prop := ∀ (a b : Word),
  ((0 < (slt a b)) ↔ (1 = (slt a b)))

def iteOrder_ltBoolEq : Prop := ∀ (a b : Word),
  ((0 < (eq a b)) ↔ (1 = (eq a b)))

def iteOrder_ltBoolIsZero : Prop := ∀ (a : Word),
  ((0 < (iszero a)) ↔ (1 = (iszero a)))

def propEq_add : Prop := ∀ (k l a : Word),
  ((k = (add l a)) ↔ ((sub k l) = a))

def propEq_sub : Prop := ∀ (k l a : Word),
  ((k = (sub l a)) ↔ ((sub l k) = a))

def propEq_xor : Prop := ∀ (k l a : Word),
  ((k = (xor l a)) ↔ ((xor k l) = a))

def propEq_not : Prop := ∀ (k a : Word),
  ((k = (not a)) ↔ ((not k) = a))

def propEq_addAdd : Prop := ∀ (k a l b : Word),
  (((add k a) = (add l b)) ↔ ((add (sub k l) a) = b))

def propEq_notNot : Prop := ∀ (a b : Word),
  (((not a) = (not b)) ↔ (a = b))

def propEq_oneEq : Prop := ∀ (a b : Word),
  ((1 = (eq a b)) ↔ (a = b))

def propEq_oneLt : Prop := ∀ (a b : Word),
  ((1 = (lt a b)) ↔ (a < b))

def propEq_oneIsZero : Prop := ∀ (a : Word),
  ((1 = (iszero a)) ↔ (0 = a))

def propEq_zeroIsZeroLt : Prop := ∀ (a b : Word),
  ((0 = (iszero (lt a b))) ↔ (1 = (lt a b)))

def propEq_zeroIsZeroSlt : Prop := ∀ (a b : Word),
  ((0 = (iszero (slt a b))) ↔ (1 = (slt a b)))

def propEq_zeroIsZeroEq : Prop := ∀ (a b : Word),
  ((0 = (iszero (eq a b))) ↔ (1 = (eq a b)))

def propEq_zeroIsZeroIsZero : Prop := ∀ (a : Word),
  ((0 = (iszero (iszero a))) ↔ (1 = (iszero a)))

def propEq_zeroIsZero : Prop := ∀ (a : Word),
  ((0 = (iszero a)) ↔ (¬(0 = a)))

def propEq_zeroEq : Prop := ∀ (a b : Word),
  ((0 = (eq a b)) ↔ (¬(a = b)))

def propEq_zeroLt : Prop := ∀ (a b : Word),
  ((0 = (lt a b)) ↔ (b ≤ a))

def propEq_zeroSub : Prop := ∀ (a b : Word),
  ((0 = (sub a b)) ↔ (a = b))

def propEq_zeroOr : Prop := ∀ (a b : Word),
  ((0 = (or a b)) ↔ ((0 = a) ∧ (0 = b)))

def propEq_selfAdd : Prop := ∀ (a b : Word),
  ((a = (add a b)) ↔ (0 = b))

def propOdd_mul : Prop := ∀ (k l a m : Word),
  (mul l m) = 1 →
  ((k = (mul l a)) ↔ ((mul k m) = a))

def propLogic_orNotAnd : Prop := ∀ (p q : Prop),
  ((((¬p) ∧ q) ∨ p) ↔ (q ∨ p))

def propLogic_orAndNot : Prop := ∀ (p q : Prop),
  ((p ∨ ((¬p) ∧ q)) ↔ (p ∨ q))

def propLogic_leqOrZero : Prop := ∀ (a k : Word),
  (((a ≤ k) ∨ (0 = a)) ↔ (a ≤ k))

def propLogic_zeroOrLeq : Prop := ∀ (a k : Word),
  (((0 = a) ∨ (a ≤ k)) ↔ (a ≤ k))

def propLogic_leqOrGt : Prop := ∀ (a k l : Word),
  l = (add k 1) →
  (((a ≤ k) ∨ (l ≤ a)) ↔ True)

def propLogic_notTrue : Prop :=
  ((¬True) ↔ False)

def propLogic_notFalse : Prop :=
  ((¬False) ↔ True)

def propLogic_notNot : Prop := ∀ (p : Prop),
  ((¬(¬p)) ↔ p)

def propLogic_notGt : Prop := ∀ (a b : Word),
  ((¬(a > b)) ↔ (a ≤ b))

def propLogic_notGeq : Prop := ∀ (a b : Word),
  ((¬(a ≥ b)) ↔ (a < b))

def propLogic_notLt : Prop := ∀ (a b : Word),
  ((¬(a < b)) ↔ (b ≤ a))

def propLogic_notLeq : Prop := ∀ (a b : Word),
  ((¬(a ≤ b)) ↔ (b < a))

def propLogic_notAnd : Prop := ∀ (p q : Prop),
  ((¬(p ∧ q)) ↔ ((¬p) ∨ (¬q)))

def propLogic_notOr : Prop := ∀ (p q : Prop),
  ((¬(p ∨ q)) ↔ ((¬p) ∧ (¬q)))

def propLogic_notOneLt : Prop := ∀ (a b : Word),
  ((¬(1 = (lt a b))) ↔ (0 = (lt a b)))

def propLogic_notOneSlt : Prop := ∀ (a b : Word),
  ((¬(1 = (slt a b))) ↔ (0 = (slt a b)))

def propLogic_notOneEq : Prop := ∀ (a b : Word),
  ((¬(1 = (eq a b))) ↔ (0 = (eq a b)))

def propLogic_notOneIsZero : Prop := ∀ (a : Word),
  ((¬(1 = (iszero a))) ↔ (0 = (iszero a)))

def propLogic_notZeroLt : Prop := ∀ (a b : Word),
  ((¬(0 = (lt a b))) ↔ (1 = (lt a b)))

def propLogic_notZeroSlt : Prop := ∀ (a b : Word),
  ((¬(0 = (slt a b))) ↔ (1 = (slt a b)))

def propLogic_notZeroEq : Prop := ∀ (a b : Word),
  ((¬(0 = (eq a b))) ↔ (1 = (eq a b)))

def propLogic_notZeroIsZero : Prop := ∀ (a : Word),
  ((¬(0 = (iszero a))) ↔ (1 = (iszero a)))

def propLogic_falseAnd : Prop := ∀ (p : Prop),
  ((False ∧ p) ↔ False)

def propLogic_andFalse : Prop := ∀ (p : Prop),
  ((p ∧ False) ↔ False)

def propLogic_trueAnd : Prop := ∀ (p : Prop),
  ((True ∧ p) ↔ p)

def propLogic_andTrue : Prop := ∀ (p : Prop),
  ((p ∧ True) ↔ p)

def propLogic_trueOr : Prop := ∀ (p : Prop),
  ((True ∨ p) ↔ True)

def propLogic_orTrue : Prop := ∀ (p : Prop),
  ((p ∨ True) ↔ True)

def propLogic_orFalse : Prop := ∀ (p : Prop),
  ((p ∨ False) ↔ p)

def propLogic_falseOr : Prop := ∀ (p : Prop),
  ((False ∨ p) ↔ p)

def propLogic_andOrL : Prop := ∀ (p q : Prop),
  ((p ∧ (p ∨ q)) ↔ p)

def propLogic_andOrR : Prop := ∀ (p q : Prop),
  ((p ∧ (q ∨ p)) ↔ p)

def propLogic_orAndL : Prop := ∀ (p q : Prop),
  ((p ∨ (p ∧ q)) ↔ p)

def propLogic_orAndR : Prop := ∀ (p q : Prop),
  ((p ∨ (q ∧ p)) ↔ p)

def propLogic_implTrue : Prop := ∀ (p : Prop),
  ((p → True) ↔ True)

def propLogic_trueImpl : Prop := ∀ (p : Prop),
  ((True → p) ↔ p)

def propLogic_falseImpl : Prop := ∀ (p : Prop),
  ((False → p) ↔ True)

def propLogic_implSelf : Prop := ∀ (p : Prop),
  ((p → p) ↔ True)

def knownMul_guard1 : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((a = (div (mul a b) b)) ∨ (0 = b)) ↔ True)

def knownMul_guard2 : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((a = (div (mul b a) b)) ∨ (0 = b)) ↔ True)

def knownMul_guard3 : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  ((((div (mul a b) b) = a) ∨ (0 = b)) ↔ True)

def knownMul_guard4 : Prop := ∀ (b a aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  ((((div (mul b a) b) = a) ∨ (0 = b)) ↔ True)

def knownMul_guardSwap1 : Prop := ∀ (b a aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((0 = b) ∨ (a = (div (mul a b) b))) ↔ True)

def knownMul_guardSwap2 : Prop := ∀ (b a aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((0 = b) ∨ (a = (div (mul b a) b))) ↔ True)

def knownMul_guardSwap3 : Prop := ∀ (b a aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((0 = b) ∨ ((div (mul a b) b) = a)) ↔ True)

def knownMul_guardSwap4 : Prop := ∀ (b a aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((0 = b) ∨ ((div (mul b a) b) = a)) ↔ True)

def knownMul_check1 : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  ((a = (div (mul a b) b)) ↔ ((¬(0 = b)) ∨ (0 = a)))

def knownMul_check2 : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  ((a = (div (mul b a) b)) ↔ ((¬(0 = b)) ∨ (0 = a)))

def knownMul_check3 : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((div (mul a b) b) = a) ↔ ((¬(0 = b)) ∨ (0 = a)))

def knownMul_check4 : Prop := ∀ (b a aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (umax 1 bHigh)) →
  (((div (mul b a) b) = a) ↔ ((¬(0 = b)) ∨ (0 = a)))

def ones_lit : Prop := ∀ (k : Word),
  Ones k k

def ones_and : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  Ones (and a b) (and aOnes bOnes)

def ones_or : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  Ones (or a b) (or aOnes bOnes)

def ones_xor : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  Ones (xor a b) (or aOnes bOnes)

def ones_shr : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  Ones (shr k a) (shr k aOnes)

def ones_shl : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  Ones (shl k a) (shl k aOnes)

def ones_lt : Prop := ∀ (a b : Word),
  Ones (lt a b) 1

def ones_gt : Prop := ∀ (a b : Word),
  Ones (gt a b) 1

def ones_leq : Prop := ∀ (a b : Word),
  Ones (leq a b) 1

def ones_geq : Prop := ∀ (a b : Word),
  Ones (geq a b) 1

def ones_slt : Prop := ∀ (a b : Word),
  Ones (slt a b) 1

def ones_sgt : Prop := ∀ (a b : Word),
  Ones (sgt a b) 1

def ones_eq : Prop := ∀ (a b : Word),
  Ones (eq a b) 1

def ones_iszero : Prop := ∀ (a : Word),
  Ones (iszero a) 1

def ones_clz : Prop := ∀ (a : Word),
  Ones (clz a) 511

def ones_ite : Prop := ∀ (c a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  Ones (ite c a b) (or aOnes bOnes)

def ones_min : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  Ones (umin a b) (shr (clz (umin aOnes bOnes)) 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def ones_max : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  Ones (umax a b) (shr (clz (umax aOnes bOnes)) 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def ones_add : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  (shr (clz aOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935) ≤ (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 (shr (clz bOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935)) →
  Ones (add a b) (shr (clz (add (shr (clz aOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935) (shr (clz bOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935))) 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def ones_mulPower : Prop := ∀ (k a aOnes : Word),
  Ones a aOnes →
  (and k (sub k 1)) = 0 →
  Ones (mul k a) (mul k aOnes)

def ones_zeroMul : Prop := ∀ (a b aOnes : Word),
  Ones a aOnes →
  aOnes = 0 →
  Ones (mul a b) 0

def ones_mulZero : Prop := ∀ (a b bOnes : Word),
  Ones b bOnes →
  bOnes = 0 →
  Ones (mul a b) 0

def ones_mul : Prop := ∀ (a b aOnes bOnes : Word),
  Ones a aOnes →
  Ones b bOnes →
  (shr (clz aOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935) ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 (shr (clz bOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935)) →
  Ones (mul a b) (shr (clz (mul (shr (clz aOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935) (shr (clz bOnes) 115792089237316195423570985008687907853269984665640564039457584007913129639935))) 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def low_lit : Prop := ∀ (k : Word),
  Low k k

def low_sub : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  aHigh ≤ k →
  Low (sub k a) (sub k aHigh)

def low_max : Prop := ∀ (a b aLow bLow : Word),
  Low a aLow →
  Low b bLow →
  Low (umax a b) (umax aLow bLow)

def high_lit : Prop := ∀ (k : Word),
  High k k

def high_and : Prop := ∀ (k a : Word),
  High (and k a) k

def high_modZero : Prop := ∀ (a : Word),
  High (mod a 0) 0

def high_mod : Prop := ∀ (a k : Word),
  k ≠ 0 →
  High (mod a k) (sub k 1)

def high_div : Prop := ∀ (a k aHigh : Word),
  High a aHigh →
  High (div a k) (div aHigh k)

def high_zeroMul : Prop := ∀ (a : Word),
  High (mul 0 a) 0

def high_mul : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  k ≠ 0 →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) →
  High (mul k a) (mul k aHigh)

def high_add : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  k ≤ (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 aHigh) →
  High (add k a) (add k aHigh)

def high_shr : Prop := ∀ (k a aHigh : Word),
  High a aHigh →
  High (shr k a) (shr k aHigh)

def structure_add : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 bHigh) →
  High (add a b) (add aHigh bHigh)

def structure_mulZero : Prop := ∀ (a b bHigh : Word),
  High b bHigh →
  bHigh = 0 →
  High (mul a b) 0

def structure_mul : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  aHigh ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 bHigh) →
  High (mul a b) (mul aHigh bHigh)

def structure_divLit : Prop := ∀ (a k aHigh : Word),
  High a aHigh →
  High (div a k) (div aHigh k)

def structure_div : Prop := ∀ (a b aHigh : Word),
  High a aHigh →
  High (div a b) aHigh

def structure_modLit : Prop := ∀ (a k aHigh : Word),
  High a aHigh →
  k ≠ 0 →
  High (mod a k) (umin (sub k 1) aHigh)

def structure_mod : Prop := ∀ (a b aHigh : Word),
  High a aHigh →
  High (mod a b) aHigh

def structure_min : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  High (umin a b) (umin aHigh bHigh)

def structure_max : Prop := ∀ (a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  High (umax a b) (umax aHigh bHigh)

def structure_ite : Prop := ∀ (c a b aHigh bHigh : Word),
  High a aHigh →
  High b bHigh →
  High (ite c a b) (umax aHigh bHigh)

def hidden_orL : Prop := ∀ (m a b aOnes bNew : Word),
  Ones a aOnes →
  (and m aOnes) = 0 →
  (and m b) = (and m bNew) →
  (and m (or a b)) = (and m bNew)

def hidden_orR : Prop := ∀ (m a b bOnes aNew : Word),
  Ones b bOnes →
  (and m bOnes) = 0 →
  (and m a) = (and m aNew) →
  (and m (or a b)) = (and m aNew)

def hidden_or : Prop := ∀ (m a b aNew bNew : Word),
  (and m a) = (and m aNew) →
  (and m b) = (and m bNew) →
  (and m (or a b)) = (and m (or aNew bNew))

def hidden_and : Prop := ∀ (m k a aNew : Word),
  (and (and m k) a) = (and (and m k) aNew) →
  (and m (and k a)) = (and m (and k aNew))

def hidden_shl : Prop := ∀ (m k a aNew : Word),
  k < 256 →
  (and (shr k m) a) = (and (shr k m) aNew) →
  (and m (shl k a)) = (and m (shl k aNew))

def hidden_shr : Prop := ∀ (m k a aNew : Word),
  k < 256 →
  (and (shl k m) a) = (and (shl k m) aNew) →
  (and m (shr k a)) = (and m (shr k aNew))

def hidden_mul : Prop := ∀ (m k a aNew : Word),
  k ≠ 0 →
  (and k (sub k 1)) = 0 →
  (and (div m k) a) = (and (div m k) aNew) →
  (and m (mul k a)) = (and m (mul k aNew))

def hidden_same : Prop := ∀ (m a : Word),
  (and m a) = (and m a)

def field_lit : Prop := ∀ (m k l : Word),
  (and m (shr k l)) = (and m (shr k l))

def field_or : Prop := ∀ (m k a b aNew bNew : Word),
  (and m (shr k a)) = aNew →
  (and m (shr k b)) = bNew →
  (and m (shr k (or a b))) = (or aNew bNew)

def field_andZero : Prop := ∀ (m k l a : Word),
  (and m (shr k l)) = 0 →
  (and m (shr k (and l a))) = 0

def field_and : Prop := ∀ (m k l a aNew : Word),
  (and m (shr k a)) = aNew →
  (and m (shr k (and l a))) = (and (and m (shr k l)) aNew)

def field_mulZero : Prop := ∀ (m k l a : Word),
  l ≠ 0 →
  (and l (sub l 1)) = 0 →
  (and m (shr k (mul l 115792089237316195423570985008687907853269984665640564039457584007913129639935))) = 0 →
  (and m (shr k (mul l a))) = 0

def field_mul : Prop := ∀ (m k l a aNew : Word),
  l ≠ 0 →
  (and l (sub l 1)) = 0 →
  (sub 255 (clz l)) ≤ k →
  (shr k (shl k m)) = m →
  (and m (shr (sub k (sub 255 (clz l))) a)) = aNew →
  (and m (shr k (mul l a))) = aNew

def field_shlZero : Prop := ∀ (m k l a : Word),
  (and m (shr k (shl l 115792089237316195423570985008687907853269984665640564039457584007913129639935))) = 0 →
  (and m (shr k (shl l a))) = 0

def field_shl : Prop := ∀ (m k l a aNew : Word),
  l ≤ k →
  (shr k (shl k m)) = m →
  (and m (shr (sub k l) a)) = aNew →
  (and m (shr k (shl l a))) = aNew

def field_here : Prop := ∀ (m k a : Word),
  k = 0 →
  (and m (shr k a)) = (and m a)

def interval_lit : Prop := ∀ (k : Word),
  Within k k k

def interval_mod : Prop := ∀ (a k : Word),
  k ≠ 0 →
  Within (mod a k) 0 (sub k 1)

def interval_add : Prop := ∀ (k a aFrom aTo : Word),
  Within a aFrom aTo →
  Within (add k a) (add aFrom k) (add aTo k)

def interval_subFrom : Prop := ∀ (k a aFrom aTo : Word),
  Within a aFrom aTo →
  Within (sub k a) (sub k aTo) (sub k aFrom)

def interval_sub : Prop := ∀ (a k aFrom aTo : Word),
  Within a aFrom aTo →
  Within (sub a k) (sub aFrom k) (sub aTo k)

def interval_sexKeep : Prop := ∀ (k a aFrom aTo : Word),
  Within a aFrom aTo →
  k < 31 →
  (add aFrom (shl (add (mul 8 k) 7) 1)) ≤ (add aTo (shl (add (mul 8 k) 7) 1)) →
  (add aTo (shl (add (mul 8 k) 7) 1)) ≤ (sub (mul 2 (shl (add (mul 8 k) 7) 1)) 1) →
  Within (sex k a) aFrom aTo

def interval_sex : Prop := ∀ (k a : Word),
  k < 31 →
  Within (sex k a) (sub 0 (shl (add (mul 8 k) 7) 1)) (sub (shl (add (mul 8 k) 7) 1) 1)

def meet_empty : Prop := ∀ (a aHigh aLow : Word),
  High a aHigh →
  Low a aLow →
  aHigh < aLow →
  False

def meet_apart : Prop := ∀ (a aFrom aTo aHigh aLow : Word),
  Within a aFrom aTo →
  High a aHigh →
  Low a aLow →
  aFrom ≤ aTo →
  (umin aTo aHigh) < (umax aFrom aLow) →
  False

def meet_both : Prop := ∀ (a aFrom aTo aLow aHigh : Word),
  Within a aFrom aTo →
  Low a aLow →
  High a aHigh →
  aFrom ≤ aTo →
  Low a (umax aFrom aLow) ∧ High a (umin aTo aHigh)

def meet_gapAbove : Prop := ∀ (a aHigh aFrom aTo aLow : Word),
  High a aHigh →
  Within a aFrom aTo →
  Low a aLow →
  aHigh < aFrom →
  (umin aTo aHigh) < aLow →
  False

def meet_lowerPart : Prop := ∀ (a aHigh aFrom aTo aLow : Word),
  High a aHigh →
  Within a aFrom aTo →
  Low a aLow →
  aHigh < aFrom →
  Low a aLow ∧ High a (umin aTo aHigh)

def meet_gapBelow : Prop := ∀ (a aFrom aTo aLow aHigh : Word),
  Within a aFrom aTo →
  Low a aLow →
  High a aHigh →
  aTo < aLow →
  aHigh < (umax aFrom aLow) →
  False

def meet_upperPart : Prop := ∀ (a aFrom aTo aLow aHigh : Word),
  Within a aFrom aTo →
  Low a aLow →
  High a aHigh →
  aTo < aLow →
  Low a (umax aFrom aLow) ∧ High a aHigh

def meet_twoParts : Prop := ∀ (a aLow aHigh : Word),
  Low a aLow →
  High a aHigh →
  Low a aLow ∧ High a aHigh

def moved_add : Prop := ∀ (k a tLow tHigh : Word),
  Low (add k a) tLow →
  High (add k a) tHigh →
  Within a (sub tLow k) (sub tHigh k)

def moved_sub : Prop := ∀ (k a tHigh tLow : Word),
  High (sub k a) tHigh →
  Low (sub k a) tLow →
  Within a (sub k tHigh) (sub k tLow)

def moved_not : Prop := ∀ (a tHigh tLow : Word),
  High (not a) tHigh →
  Low (not a) tLow →
  Within a (not tHigh) (not tLow)

def fact_eqLit : Prop := ∀ (k a : Word),
  (k = a) →
  Within a k k

def fact_litEq : Prop := ∀ (a k : Word),
  (a = k) →
  Within a k k

def fact_atMost : Prop := ∀ (a k : Word),
  (a ≤ k) →
  Within a 0 k

def fact_below : Prop := ∀ (a k : Word),
  (a < k) →
  k ≠ 0 →
  Within a 0 (sub k 1)

def fact_atLeast : Prop := ∀ (k a : Word),
  (k ≤ a) →
  Within a k 115792089237316195423570985008687907853269984665640564039457584007913129639935

def fact_above : Prop := ∀ (k a : Word),
  (k < a) →
  k ≠ 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  Within a (add k 1) 115792089237316195423570985008687907853269984665640564039457584007913129639935

def chain_le : Prop := ∀ (a b bHigh : Word),
  (a ≤ b) →
  High b bHigh →
  Within a 0 bHigh

def chain_lt : Prop := ∀ (a b bHigh : Word),
  (a < b) →
  High b bHigh →
  bHigh ≠ 0 →
  Within a 0 (sub bHigh 1)

end Hevm.Rules.Statements

-- Generated from `tables` in src/EVM/Rules.hs by test/scripts/lean-export.sh. Do not edit.
import Hevm.Word

namespace Hevm.Rules.Statements

def iszero_not3 : Prop := ∀ a : Word,
  (iszero (iszero (iszero a))) = (iszero a)

def iszero_not2Lt : Prop := ∀ a b : Word,
  (iszero (iszero (lt a b))) = (lt a b)

def iszero_not2Eq : Prop := ∀ a b : Word,
  (iszero (iszero (eq a b))) = (eq a b)

def iszero_not2 : Prop := ∀ a : Word,
  (iszero (iszero a)) = (lt 0 a)

def iszero_xor : Prop := ∀ a b : Word,
  (iszero (xor a b)) = (eq a b)

def iszero_sub : Prop := ∀ a b : Word,
  (iszero (sub a b)) = (eq a b)

def iszero_or : Prop := ∀ a b : Word,
  (iszero (or a b)) = (and (iszero a) (iszero b))

def iszero_addLit : Prop := ∀ k a : Word,
  (iszero (add k a)) = (eq (sub 0 k) a)

def iszero_not : Prop := ∀ a : Word,
  (iszero (not a)) = (eq 115792089237316195423570985008687907853269984665640564039457584007913129639935 a)

def iszero_mulOdd : Prop := ∀ k a : Word,
  (mod k 2) = 1 →
  (iszero (mul k a)) = (iszero a)

def ite_false : Prop := ∀ a b : Word,
  (ite 0 a b) = b

def ite_true : Prop := ∀ k a b : Word,
  k ≠ 0 →
  (ite k a b) = a

def ite_same : Prop := ∀ c a : Word,
  (ite c a a) = a

def ite_iszero : Prop := ∀ c a b : Word,
  (ite (iszero c) a b) = (ite c b a)

def ite_zeroOne : Prop := ∀ c : Word,
  (ite c 0 1) = (iszero c)

def ite_oneZero : Prop := ∀ c : Word,
  (ite c 1 0) = (iszero (iszero c))

def ite_nestThen : Prop := ∀ c a b d : Word,
  (ite c (ite c a b) d) = (ite c a d)

def ite_nestElse : Prop := ∀ c a b d : Word,
  (ite c a (ite c b d)) = (ite c a d)

def ite_thenIsZero : Prop := ∀ c a : Word,
  (ite c (iszero c) a) = (ite c 0 a)

def ite_elseIsZero : Prop := ∀ c a : Word,
  (ite c a (iszero c)) = (ite c a 1)

def ite_elseCond : Prop := ∀ c a : Word,
  (ite c a c) = (ite c a 0)

def eqLit_add : Prop := ∀ k l a : Word,
  (eq k (add l a)) = (eq (sub k l) a)

def eqLit_sub : Prop := ∀ k l a : Word,
  (eq k (sub l a)) = (eq (sub l k) a)

def eqLit_xor : Prop := ∀ k l a : Word,
  (eq k (xor l a)) = (eq (xor k l) a)

def eqLit_not : Prop := ∀ k a : Word,
  (eq k (not a)) = (eq (not k) a)

def eq_addAdd : Prop := ∀ k a l b : Word,
  (eq (add k a) (add l b)) = (eq (add (sub k l) a) b)

def eq_notNot : Prop := ∀ a b : Word,
  (eq (not a) (not b)) = (eq a b)

def eq_addLeft : Prop := ∀ a b : Word,
  (eq a (add a b)) = (iszero b)

def eq_addRight : Prop := ∀ a b : Word,
  (eq a (add b a)) = (iszero b)

def eq_subLeft : Prop := ∀ a b : Word,
  (eq a (sub a b)) = (iszero b)

def eq_litSame : Prop := ∀ k : Word,
  (eq k k) = 1

def eq_litDiffer : Prop := ∀ k l : Word,
  k ≠ l →
  (eq k l) = 0

def eq_zeroSub : Prop := ∀ a b : Word,
  (eq 0 (sub a b)) = (eq a b)

def eq_zeroXor : Prop := ∀ a b : Word,
  (eq 0 (xor a b)) = (eq a b)

def eq_leftAdd : Prop := ∀ a b : Word,
  (eq (add a b) a) = (iszero b)

def eq_rightAdd : Prop := ∀ b a : Word,
  (eq (add b a) a) = (iszero b)

def eq_leftSub : Prop := ∀ a b : Word,
  (eq (sub a b) a) = (iszero b)

def overflow_ltAdd : Prop := ∀ a k : Word,
  k ≠ 0 →
  (lt a (add k a)) = (lt a (sub 0 k))

def overflow_addLt : Prop := ∀ k a : Word,
  k ≠ 0 →
  (lt (add k a) a) = (lt (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 k) a)

def overflow_ltSub : Prop := ∀ a k : Word,
  k ≠ 0 →
  (lt a (sub a k)) = (lt a k)

def overflow_subLt : Prop := ∀ a k : Word,
  k ≠ 0 →
  (lt (sub a k) a) = (iszero (lt a k))

def overflow_roundDown : Prop := ∀ a b : Word,
  (lt a (sub a (mod a b))) = 0

def ltSelf_lt : Prop := ∀ a : Word,
  (lt a a) = 0

def ltSelf_slt : Prop := ∀ a : Word,
  (slt a a) = 0

def ltSelf_gt : Prop := ∀ a b : Word,
  (gt a b) = (lt b a)

def ltSelf_geq : Prop := ∀ a b : Word,
  (geq a b) = (iszero (lt a b))

def ltSelf_leq : Prop := ∀ a b : Word,
  (leq a b) = (iszero (lt b a))

def ltSelf_sgt : Prop := ∀ a b : Word,
  (sgt a b) = (slt b a)

def compare_ltZero : Prop := ∀ a : Word,
  (lt a 0) = 0

def compare_maxLt : Prop := ∀ a : Word,
  (lt 115792089237316195423570985008687907853269984665640564039457584007913129639935 a) = 0

def compare_ltOne : Prop := ∀ a : Word,
  (lt a 1) = (iszero a)

def compare_sltMin : Prop := ∀ a : Word,
  (slt a 57896044618658097711785492504343953926634992332820282019728792003956564819968) = 0

def compare_maxSlt : Prop := ∀ a : Word,
  (slt 57896044618658097711785492504343953926634992332820282019728792003956564819967 a) = 0

end Hevm.Rules.Statements

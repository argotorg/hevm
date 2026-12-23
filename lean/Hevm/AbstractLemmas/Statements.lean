-- Generated from `schema` in src/EVM/SMT/AbstractLemmas.hs by test/scripts/lean-export.sh. Do not edit.
import Hevm.Word

namespace Hevm.AbstractLemmas.Statements

def comm : Prop := ∀ (a b : Word),
  (mul a b) = (mul b a)

def identity1 : Prop := ∀ (a b : Word),
  a = 0 →
  (mul a b) = 0

def identity2 : Prop := ∀ (a b : Word),
  b = 0 →
  (mul a b) = 0

def identity3 : Prop := ∀ (a b : Word),
  a = 1 →
  (mul a b) = b

def identity4 : Prop := ∀ (a b : Word),
  b = 1 →
  (mul a b) = a

def divMulLink : Prop := ∀ (a b : Word),
  (mul (div a b) b) ≤ a

def mulMono : Prop := ∀ (x y z : Word),
  x ≤ 340282366920938463463374607431768211455 →
  z ≤ 340282366920938463463374607431768211455 →
  y ≤ 340282366920938463463374607431768211455 →
  z ≤ 340282366920938463463374607431768211455 →
  x ≤ y →
  (mul x z) ≤ (mul y z)

def divMono : Prop := ∀ (x y z : Word),
  x ≤ y →
  (div x z) ≤ (div y z)

def divisorMono : Prop := ∀ (y1 y2 x : Word),
  y1 ≠ 0 →
  y1 ≤ y2 →
  (div x y2) ≤ (div x y1)

def mulDivBound1 : Prop := ∀ (a x y z : Word),
  a = (mul x y) →
  y ≤ z →
  x ≤ 340282366920938463463374607431768211455 →
  z ≤ 340282366920938463463374607431768211455 →
  (div a z) ≤ x

def mulDivBound2 : Prop := ∀ (a x y z : Word),
  a = (mul x y) →
  x ≤ z →
  y ≤ 340282366920938463463374607431768211455 →
  z ≤ 340282366920938463463374607431768211455 →
  (div a z) ≤ y

def mulDivExactL : Prop := ∀ (a y z : Word),
  a = (mul z y) →
  z ≠ 0 →
  z ≤ 340282366920938463463374607431768211455 →
  y ≤ 340282366920938463463374607431768211455 →
  (div a z) = y

def mulDivExactR : Prop := ∀ (a x z : Word),
  a = (mul x z) →
  z ≠ 0 →
  x ≤ 340282366920938463463374607431768211455 →
  z ≤ 340282366920938463463374607431768211455 →
  (div a z) = x

def divModEuclid : Prop := ∀ (a b : Word),
  b ≠ 0 →
  (add (mul (div a b) b) (mod a b)) = a

def mulModCollapse1 : Prop := ∀ (a b c : Word),
  c ≠ 0 →
  a ≤ 340282366920938463463374607431768211455 →
  b ≤ 340282366920938463463374607431768211455 →
  (mulmod a b c) = (mod (mul a b) c)

def mulModCollapse2 : Prop := ∀ (a b c : Word),
  c ≠ 0 →
  (mulmod a b c) < c

def mulModCollapse3 : Prop := ∀ (a b c : Word),
  c = 0 →
  (mulmod a b c) = 0

def mulModMax : Prop := ∀ (a b : Word),
  a ≤ 340282366920938463463374607431768211455 →
  b ≤ 340282366920938463463374607431768211455 →
  (mulmod a b 115792089237316195423570985008687907853269984665640564039457584007913129639935) = (mul a b)

def quotMulMod1 : Prop := ∀ (d x y f : Word),
  d = (div x y) →
  f ≤ y →
  (mul d f) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul d f) ≤ x ∧ (mulmod d f 115792089237316195423570985008687907853269984665640564039457584007913129639935) = 0

def quotMulMod2 : Prop := ∀ (d x y f : Word),
  d = (div x y) →
  f ≤ y →
  (mul d f) ≠ 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul d f) ≤ x ∧ (mulmod d f 115792089237316195423570985008687907853269984665640564039457584007913129639935) = (mul d f)

def quotMulModSwap1 : Prop := ∀ (d x y f : Word),
  d = (div x y) →
  f ≤ y →
  (mul f d) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul f d) ≤ x ∧ (mulmod f d 115792089237316195423570985008687907853269984665640564039457584007913129639935) = 0

def quotMulModSwap2 : Prop := ∀ (d x y f : Word),
  d = (div x y) →
  f ≤ y →
  (mul f d) ≠ 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul f d) ≤ x ∧ (mulmod f d 115792089237316195423570985008687907853269984665640564039457584007913129639935) = (mul f d)

def quotSubMulMod1 : Prop := ∀ (d x y f h : Word),
  d = (div x y) →
  h ≤ d →
  f ≤ y →
  (mul (sub d h) f) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul (sub d h) f) ≤ x ∧ (mulmod (sub d h) f 115792089237316195423570985008687907853269984665640564039457584007913129639935) = 0

def quotSubMulMod2 : Prop := ∀ (d x y f h : Word),
  d = (div x y) →
  h ≤ d →
  f ≤ y →
  (mul (sub d h) f) ≠ 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul (sub d h) f) ≤ x ∧ (mulmod (sub d h) f 115792089237316195423570985008687907853269984665640564039457584007913129639935) = (mul (sub d h) f)

def quotSubMulModSwap1 : Prop := ∀ (d x y f h : Word),
  d = (div x y) →
  h ≤ d →
  f ≤ y →
  (mul f (sub d h)) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul f (sub d h)) ≤ x ∧ (mulmod f (sub d h) 115792089237316195423570985008687907853269984665640564039457584007913129639935) = 0

def quotSubMulModSwap2 : Prop := ∀ (d x y f h : Word),
  d = (div x y) →
  h ≤ d →
  f ≤ y →
  (mul f (sub d h)) ≠ 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
  (mul f (sub d h)) ≤ x ∧ (mulmod f (sub d h) 115792089237316195423570985008687907853269984665640564039457584007913129639935) = (mul f (sub d h))

def divBound : Prop := ∀ (a b : Word),
  (div a b) ≤ a

def productBound : Prop := ∀ (a b : Word),
  a ≤ 340282366920938463463374607431768211455 →
  b ≤ 340282366920938463463374607431768211455 →
  (mul a b) ≤ 115792089237316195423570985008687907852589419931798687112530834793049593217025

def roundTrip : Prop := ∀ (e a x b q d m n : Word),
  e = (mul q b) →
  d = (div m b) →
  n = (mul x a) →
  a ≠ 0 →
  x ≤ 340282366920938463463374607431768211455 →
  a ≤ 340282366920938463463374607431768211455 →
  q = d →
  m = n →
  (div e a) ≤ x

def constMulMono : Prop := ∀ (c x y : Word),
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c) →
  y ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c) →
  x ≤ y →
  (mul c x) ≤ (mul c y)

def constCancel : Prop := ∀ (c1 c2 a x : Word),
  (mod c1 c2) = 0 →
  a = (mul c1 x) →
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c1) →
  (div a c2) = (mul (div c1 c2) x)

def nestedDiv : Prop := ∀ (c1 c2 a : Word),
  c1 ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c2) →
  (div (div a c1) c2) = (div a (mul c1 c2))

def fracReduce : Prop := ∀ (c1 c2 a x : Word),
  (mod c2 c1) = 0 →
  a = (mul c1 x) →
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c1) →
  (div a c2) = (div x (div c2 c1))

def ceilDivCancel : Prop := ∀ (c1 c2 a x : Word),
  c2 ≠ 0 →
  (mod c1 c2) = 0 →
  a = (sub (mul c1 x) 1) →
  1 ≤ x →
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c1) →
  (div a c2) = (sub (mul (div c1 c2) x) 1)

def ceilFracReduce : Prop := ∀ (c1 c2 a x : Word),
  c2 ≠ 0 →
  (mod c2 c1) = 0 →
  a = (sub (mul c1 x) 1) →
  1 ≤ x →
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c1) →
  (div a c2) ≤ (div x (div c2 c1)) ∧ (div x (div c2 c1)) ≤ (add (div a c2) 1)

def remBound1 : Prop := ∀ (a b : Word),
  (mod a b) ≤ a

def remBound2 : Prop := ∀ (a b : Word),
  b ≠ 0 →
  (mod a b) < b

def constDivBound1 : Prop := ∀ (c a m x : Word),
  m = (mul c x) →
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c) →
  a ≤ m →
  (div a c) ≤ x

def constDivBound2 : Prop := ∀ (c a m x : Word),
  m = (mul c x) →
  x ≤ (div 115792089237316195423570985008687907853269984665640564039457584007913129639935 c) →
  m ≤ a →
  x ≤ (div a c)

def telescope : Prop := ∀ (k c a b : Word),
  (mod k c) = 0 →
  a ≤ 340282366920938463463374607431768211455 →
  b ≤ 340282366920938463463374607431768211455 →
  k ≤ b →
  (div (mul a b) c) = (add (div (mul a (sub b k)) c) (mul (div k c) a))

def divStep1 : Prop := ∀ (k x z : Word),
  z ≠ 0 →
  k ≤ x →
  (div (sub x k) z) ≤ (div x z)

def divStep2 : Prop := ∀ (k x z : Word),
  z ≠ 0 →
  k ≤ x →
  (div x z) ≤ (add (div (sub x k) z) k)

def remCancel : Prop := ∀ (r c a q : Word),
  r < c →
  a = (add r (mul c q)) →
  q ≤ (div (sub 115792089237316195423570985008687907853269984665640564039457584007913129639935 r) c) →
  (div a c) = q

end Hevm.AbstractLemmas.Statements

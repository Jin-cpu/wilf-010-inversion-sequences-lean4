import Wilf.Engine

/-! Patterns are ordered quadruples. The numerals in statements are the
four separate letters, including any leading or repeated zeros. -/
namespace Wilf
open List

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

namespace Quad

def word (p : Quad) : Word := [p.a,p.b,p.c,p.d]

/-- Standardized means the support is a lower set in the natural numbers. -/
def Standard (p : Quad) := ∀ i ∈ p.word, ∀ j < i, j ∈ p.word

/-- Compare a pair of letters, preserving both order and ties. -/
def cmp (i j x y : Nat) : Bool :=
  bif Nat.beq i j then Nat.beq x y
  else bif Nat.ble i j then Nat.ble (Nat.add x 1) y else Nat.ble (Nat.add y 1) x

def test (p : Quad) (a b c d : Nat) : Bool :=
  cmp p.a p.b a b && cmp p.a p.c a c && cmp p.b p.c b c &&
  cmp p.a p.d a d && cmp p.b p.d b d && cmp p.c p.d c d

def pat (p : Quad) := Four (Census.asRule p.test)

noncomputable def A (p : Quad) (n : Nat) := count n p.pat
def WilfEq (p q : Quad) := Equivalent p.pat q.pat
def eval (p : Quad) := Census.fast p.test

theorem eval_eq (p : Quad) {n : Nat} (hn : n ≤ 12) : p.A n = p.eval n :=
  Census.fast_correct _ hn

theorem cmp_iff (i j x y : Nat) : cmp i j x y = true ↔
    (i < j ↔ x < y) ∧ (i = j ↔ x = y) := by
  simp only [cmp,Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq]
  split
  · rw [Nat.beq_eq]; omega
  · split <;> rw [Nat.ble_eq] <;> simp only [Nat.add] <;> omega

/-- A pattern occurrence means precisely the same weak order. -/
theorem order_iff (p : Quad) (a b c d : Nat) :
    p.test a b c d = true ↔
    ((p.a < p.b ↔ a < b) ∧ (p.a = p.b ↔ a = b)) ∧
    ((p.a < p.c ↔ a < c) ∧ (p.a = p.c ↔ a = c)) ∧
    ((p.b < p.c ↔ b < c) ∧ (p.b = p.c ↔ b = c)) ∧
    ((p.a < p.d ↔ a < d) ∧ (p.a = p.d ↔ a = d)) ∧
    ((p.b < p.d ↔ b < d) ∧ (p.b = p.d ↔ b = d)) ∧
    ((p.c < p.d ↔ c < d) ∧ (p.c = p.d ↔ c = d)) := by
  simp only [test,Bool.and_eq_true,cmp_iff,and_assoc]

theorem pat_congr (p : Quad) (r : Census.Rule)
    (h : ∀ a b c d, p.test a b c d = true ↔ r a b c d) : p.pat = Four r := by
  unfold pat
  congr 1
  funext a b c d
  exact propext (h a b c d)

theorem WilfEq.refl (p : Quad) : p.WilfEq p := fun _ => rfl
theorem WilfEq.symm {p q : Quad} (h : p.WilfEq q) : q.WilfEq p := Equivalent.symm h
theorem WilfEq.trans {p q r : Quad} (h : p.WilfEq q) (k : q.WilfEq r) : p.WilfEq r :=
  Equivalent.trans h k

end Quad
end Wilf

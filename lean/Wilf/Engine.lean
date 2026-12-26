import Wilf.Bits

namespace Wilf.Census
open List

/-- Here n is the number of positions *after* the next one. -/
structure State (p : Test) (w : Word) (n b q t : Nat) : Prop where
  last : ∀ x < 12, b.testBit x = true ↔ one (asRule p) w x
  pair : 1 ≤ n → ∀ x < 12, ∀ y < 12, q.testBit (12*x+y) = true ↔ two (asRule p) w x y
  triple : 2 ≤ n → ∀ x < 12, ∀ y < 12, ∀ z < 12,
    t.testBit (144*x+(12*y+z)) = true ↔ three (asRule p) w x y z

variable {p : Test} {w : Word} {n b q t x k : Nat}

theorem start (p : Test) (n : Nat) : State p [] n 0 0 initial := by
  constructor
  · intro i _
    simp [one]
  · intro _ i _ j _
    simp [two]
  · intro _ i l j r z h
    rw [initial,test_cube _ l r h]
    simp [three,Nat.beq_eq,Nat.ble_eq]
    omega

theorem State.next (s : State p w (n+1) b q t) (hx : x < 12) :
    State p (w ++ [x]) n (update b q 12 x)
      (if n = 0 then 0 else update q t 144 x)
      (if n ≤ 1 then 0 else update t (table p) 1728 x) := by
  constructor
  · intro i l
    rw [test_update _ _ _ _ l,Bool.or_eq_true,s.last _ l,s.pair (by omega) _ hx _ l,one_snoc]
  · intro e i l j r
    rw [ite_eq_right (by omega),test_update _ _ _ _ (by omega),Bool.or_eq_true,
      s.pair (by omega) _ l _ r,s.triple (by omega) _ hx _ l _ r,two_snoc]
  · intro e i l j r z h
    rw [ite_eq_right (by omega),test_update _ _ _ _ (by omega),Bool.or_eq_true,
      s.triple (by omega) _ l _ r _ h,test_table _ hx l r h,three_snoc]
    rfl

theorem State.valid (s : State p w n b q t) (h : OK (asRule p) w) (m : x < 12) :
    free b x = true ↔ OK (asRule p) (w ++ [x]) := by
  rw [free_iff,s.last _ m,ok_snoc,and_iff_right h]

/-- Extensional identity. Exposing a literal to the kernel lets distinct
prefixes with the same unfinished patterns share a reduction. -/
def force (x : Nat) (f : Nat → Nat) :=
  Nat.casesOn (motive := fun _ => Nat) (Nat.add x 1) 0 f

theorem force_eq (x : Nat) (f : Nat → Nat) : force x f = f x := rfl

def lastSum (k b : Nat) := addUp k (fun x => bif free b x then 1 else 0)

def go (r n : Nat) := Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat)
  (fun k b _ _ => lastSum k b)
  (fun i step k b q t =>
    addUp k (fun x =>
      bif free b x then
        force (update b q 12 x) (fun nb =>
          bif Nat.beq i 0 then lastSum (Nat.add k 1) nb else
          force (update q t 144 x) (fun nq =>
            bif Nat.beq i 1 then step (Nat.add k 1) nb nq 0 else
            force (update t r 1728 x) (fun nt =>
              step (Nat.add k 1) nb nq nt)))
      else 0)) n

theorem go_succ (r n k b q t : Nat) :
    go r (n+1) k b q t =
    addUp k (fun x => if free b x = true then
      go r n (k+1) (update b q 12 x)
        (if n = 0 then 0 else update q t 144 x)
        (if n ≤ 1 then 0 else update t r 1728 x)
      else 0) := by
  change addUp k _ = _
  apply addUp_congr
  intro x _
  cases e : free b x
  · rfl
  · cases n with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ j =>
        simp only [Bool.cond_true,ite_true,force_eq,show (j+2).beq 0 = false from rfl,
          show (j+2).beq 1 = false from rfl,Bool.cond_false,show ¬ j+2 = 0 by omega,
          show ¬ j+2 ≤ 1 by omega,ite_false]
        rfl

theorem go_correct (s : State p w n b q t) (h : OK (asRule p) w)
    (room : k + n ≤ 12) : go (table p) n k b q t = ways (asRule p) w k (n+1) := by
  induction n generalizing w b q t k with
  | zero =>
    rw [ways_succ]
    change lastSum k b = _
    unfold lastSum
    apply addUp_congr
    intro x m
    have v := s.valid h (show x < 12 by omega)
    cases e : free b x
    · exact (reject (fun j => (Bool.eq_false_iff.mp e) (v.mpr j)) _ _).symm
    · exact (accept (v.mp e) _).symm
  | succ n ih =>
    rw [go_succ,ways_succ]
    apply addUp_congr
    intro x m
    have v := s.valid h (show x < 12 by omega)
    split
    · rename_i e
      exact ih (s.next (by omega)) (v.mp e) (by omega)
    · rename_i e
      exact (reject (fun j => e (v.mpr j)) _ _).symm

/-- Kernel-computable count. Correctness is asserted only for 0 ≤ n ≤ 12. -/
def fast (p : Test) : Nat → Nat
  | 0 => 1
  | n+1 => go (table p) n 1 0 0 initial

theorem fast_correct (p : Test) {n : Nat} (h : n ≤ 12) :
    count n (Four (asRule p)) = fast p n := by
  rw [count_eq]
  cases n with
  | zero => exact accept (ok_nil _) _
  | succ n => exact (go_correct (start p n) (ok_nil _) (by omega)).symm

#print axioms fast_correct
end Wilf.Census

import Wilf.Polys

namespace Wilf.Moments
open List Occ

/-- Sum the weights of the first n coefficients, starting at exponent base j. -/
def terms (r j : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => j^r * f 0 + terms r (j+1) (fun i => f (i+1)) n

theorem terms_zero (r n j : Nat) : terms r j (fun _ => 0) n = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem terms_coeff (r j n : Nat) (l : List Nat) (h : l.length ≤ n) :
    terms r j (coeff l) n = wt r j l := by
  induction l generalizing j n with
  | nil =>
    change terms r j (fun _ => 0) n = 0
    exact terms_zero _ _ _
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [terms,wt]
      change j ^ r * a + terms r (j+1) (coeff l) n = _
      rw [ih _ _ (by simpa using h)]

end Wilf.Moments

namespace Wilf.Quad
open List Occ Moments Polys

/-- For positive r this is the sum of the r-th powers of all occurrence
counts, with the zero term omitted. The support bound is Polys.no_larger. -/
noncomputable def powerSum (p : Quad) (r : Nat) :=
  terms r 1 (fun i => p.N 10 (i+1)) 210

theorem sum_correct {l : List Nat} {p : Quad} (h : Correct p l) (e : l.length ≤ 211)
    (r : Nat) : p.powerSum r = moment r l := by
  have f : (fun i => p.N 10 (i+1)) = coeff l.tail := by
    funext i
    rw [N,h (i+1)]
    cases l <;> rfl
  rw [powerSum,f,moment,terms_coeff]
  rw [length_tail]
  omega

theorem sum_strong {p q : Quad} (e : p.StrongEq q) (r : Nat) :
    p.powerSum r = q.powerSum r := by
  have f : (fun i => p.N 10 (i+1)) = (fun i => q.N 10 (i+1)) :=
    funext fun _ => e 10 _
  rw [powerSum,powerSum,f]

noncomputable def orderedPairs (p : Quad) := p.powerSum 2 - p.powerSum 1

theorem second_difference :
    (⟨3,0,1,2⟩ : Quad).powerSum 1 = 876 ∧ (⟨3,2,0,1⟩ : Quad).powerSum 1 = 876 ∧
    (⟨3,0,1,2⟩ : Quad).powerSum 2 = 1364 ∧ (⟨3,2,0,1⟩ : Quad).powerSum 2 = 1362 := by
  rw [sum_correct h3012 (by decide),sum_correct h3201 (by decide),
      sum_correct h3012 (by decide),sum_correct h3201 (by decide)]
  decide +kernel

end Wilf.Quad

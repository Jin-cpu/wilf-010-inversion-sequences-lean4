import Wilf.StrongClass
import Wilf.Tail3021
import Wilf.Tail3120

namespace Wilf.Quad
open Occ List

theorem duo_strong (p q : Quad) : StrongEq p q ↔ duo p = duo q := by
  rw [strong_two,duo_correct,duo_correct,Prod.mk.injEq]
  rfl

/-- At length 10, no single coefficient of the occurrence polynomial
separates all classes. Two coefficients are optimal. -/
theorem one_bin_fails (k : Nat) :
    ∃ p q : Quad, p.Standard ∧ q.Standard ∧ p.N 10 k = q.N 10 k ∧ ¬ p.StrongEq q := by
  match k with
  | 0 =>
    refine ⟨_,_,std3012,std3201,?_,weak_fail⟩
    rw [N,N,dist_zero,dist_zero]
    exact agree11 _ (by decide)
  | 1 =>
    refine ⟨_,_,std3012,std3201,?_,weak_fail⟩
    have a := (duo_correct _).symm.trans d3012
    have b := (duo_correct _).symm.trans d3201
    exact (Prod.mk.inj a).1.trans (Prod.mk.inj b).1.symm
  | 2 =>
    refine ⟨⟨3,2,0,1⟩,⟨3,2,1,0⟩,std3201,standardB_iff.mp (by decide),?_,?_⟩
    · have a := (duo_correct _).symm.trans d3201
      have b := (duo_correct _).symm.trans d3210
      exact (Prod.mk.inj a).2.trans (Prod.mk.inj b).2.symm
    · rw [duo_strong,d3201,d3210]
      decide
  | n+3 =>
    refine ⟨⟨3,0,2,1⟩,⟨3,1,2,0⟩,standardB_iff.mp (by decide),
      standardB_iff.mp (by decide),?_,?_⟩
    · exact (big3021 _ (by omega)).trans (big3120 _ (by omega)).symm
    · rw [duo_strong,d3021,d3120]
      decide

#print axioms one_bin_fails
end Wilf.Quad

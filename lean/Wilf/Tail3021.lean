import Wilf.Early
namespace Wilf.Occ

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def t3021 := Digits.packed (⟨3,0,2,1⟩ : Quad).test
private theorem f3021 : quick (hit 3) t3021 9 1 0 0 0 0 0 0 = 9 := by decide +kernel
private theorem g3021 : quick (hit 4) t3021 9 1 0 0 0 0 0 0 = 9 := by decide +kernel
private theorem h3021 : quick (overflow 5) t3021 9 1 0 0 0 0 0 0 = 0 := by decide +kernel

theorem big3021 (k : Nat) (h : 3 ≤ k) :
    dist (⟨3,0,2,1⟩ : Quad).pat 10 k = (if k < 5 then 9 else 0) := by
  by_cases l : k < 5
  · rw [ite_eq_left l]
    have v : k = 3 ∨ k = 4 := by omega
    rcases v with rfl|rfl
    · exact ((fast_tally ⟨3,0,2,1⟩ (hit 3) 9).trans
        (tally_hit _ (Nat.le_refl 10) _)).symm.trans f3021
    · exact ((fast_tally ⟨3,0,2,1⟩ (hit 4) 9).trans
        (tally_hit _ (Nat.le_refl 10) _)).symm.trans g3021
  · rw [ite_eq_right l]
    apply no_big (cap := 5) _ k (by omega)
    exact ((fast_tally ⟨3,0,2,1⟩ (overflow 5) 9).trans
      (tally_correct _ _ (Nat.le_refl 10))).symm.trans h3021

#print axioms big3021
end Wilf.Occ

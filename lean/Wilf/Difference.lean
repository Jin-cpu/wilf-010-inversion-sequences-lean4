import Wilf.Patterns

namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a3012 : (⟨3,0,1,2⟩ : Quad).A 12 = 6751302 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a3201 : (⟨3,2,0,1⟩ : Quad).A 12 = 6751299 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem diff12 : (⟨3,0,1,2⟩ : Quad).A 12 = (⟨3,2,0,1⟩ : Quad).A 12 + 3 := by
  rw [a3012,a3201]

theorem not_wilf3012 : ¬ (⟨3,0,1,2⟩ : Quad).WilfEq ⟨3,2,0,1⟩ := by
  intro h
  have e : (⟨3,0,1,2⟩ : Quad).A 12 = (⟨3,2,0,1⟩ : Quad).A 12 := h 12
  rw [a3012,a3201] at e
  contradiction

#print axioms diff12
#print axioms not_wilf3012
end Wilf.Quad

import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0021 : (⟨0,0,2,1⟩ : Quad).A 12 = 208012 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1023 : (⟨1,0,2,3⟩ : Quad).A 12 = 2347272 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2021 : (⟨2,0,2,1⟩ : Quad).A 12 = 6489096 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0021
#print axioms a1023
#print axioms a2021
end Wilf.Quad

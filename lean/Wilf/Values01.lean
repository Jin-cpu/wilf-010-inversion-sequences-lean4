import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0000 : (⟨0,0,0,0⟩ : Quad).A 12 = 3806339 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1001 : (⟨1,0,0,1⟩ : Quad).A 12 = 6278750 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1320 : (⟨1,3,2,0⟩ : Quad).A 12 = 5948864 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0000
#print axioms a1001
#print axioms a1320
end Wilf.Quad

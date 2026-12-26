import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0211 : (⟨0,2,1,1⟩ : Quad).A 12 = 4213597 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1200 : (⟨1,2,0,0⟩ : Quad).A 12 = 5971263 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2130 : (⟨2,1,3,0⟩ : Quad).A 12 = 5946200 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0211
#print axioms a1200
#print axioms a2130
end Wilf.Quad

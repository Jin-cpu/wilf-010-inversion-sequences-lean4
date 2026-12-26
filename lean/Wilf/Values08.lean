import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0112 : (⟨0,1,1,2⟩ : Quad).A 12 = 423377 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1100 : (⟨1,1,0,0⟩ : Quad).A 12 = 5978257 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2100 : (⟨2,1,0,0⟩ : Quad).A 12 = 6538642 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0112
#print axioms a1100
#print axioms a2100
end Wilf.Quad

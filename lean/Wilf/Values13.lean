import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0213 : (⟨0,2,1,3⟩ : Quad).A 12 = 764374 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1202 : (⟨1,2,0,2⟩ : Quad).A 12 = 5879396 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2201 : (⟨2,2,0,1⟩ : Quad).A 12 = 6333090 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0213
#print axioms a1202
#print axioms a2201
end Wilf.Quad

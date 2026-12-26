import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0221 : (⟨0,2,2,1⟩ : Quad).A 12 = 2819947 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1203 : (⟨1,2,0,3⟩ : Quad).A 12 = 3836752 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2301 : (⟨2,3,0,1⟩ : Quad).A 12 = 6357166 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0221
#print axioms a1203
#print axioms a2301
end Wilf.Quad

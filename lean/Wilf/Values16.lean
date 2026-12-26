import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0312 : (⟨0,3,1,2⟩ : Quad).A 12 = 4519321 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1230 : (⟨1,2,3,0⟩ : Quad).A 12 = 5024621 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a3102 : (⟨3,1,0,2⟩ : Quad).A 12 = 6750108 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0312
#print axioms a1230
#print axioms a3102
end Wilf.Quad

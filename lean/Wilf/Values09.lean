import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0122 : (⟨0,1,2,2⟩ : Quad).A 12 = 1208525 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1102 : (⟨1,1,0,2⟩ : Quad).A 12 = 3629922 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2101 : (⟨2,1,0,1⟩ : Quad).A 12 = 6659307 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0122
#print axioms a1102
#print axioms a2101
end Wilf.Quad

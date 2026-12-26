import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0132 : (⟨0,1,3,2⟩ : Quad).A 12 = 974427 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1120 : (⟨1,1,2,0⟩ : Quad).A 12 = 4651216 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2110 : (⟨2,1,1,0⟩ : Quad).A 12 = 6460361 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0132
#print axioms a1120
#print axioms a2110
end Wilf.Quad

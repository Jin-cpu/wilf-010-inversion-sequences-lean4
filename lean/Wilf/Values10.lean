import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0123 : (⟨0,1,2,3⟩ : Quad).A 12 = 120764 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1110 : (⟨1,1,1,0⟩ : Quad).A 12 = 5713839 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2103 : (⟨2,1,0,3⟩ : Quad).A 12 = 5399189 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0123
#print axioms a1110
#print axioms a2103
end Wilf.Quad

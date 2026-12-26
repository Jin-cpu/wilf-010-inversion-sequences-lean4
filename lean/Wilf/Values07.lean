import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0111 : (⟨0,1,1,1⟩ : Quad).A 12 = 3176982 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1032 : (⟨1,0,3,2⟩ : Quad).A 12 = 3628123 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2031 : (⟨2,0,3,1⟩ : Quad).A 12 = 5946475 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0111
#print axioms a1032
#print axioms a2031
end Wilf.Quad

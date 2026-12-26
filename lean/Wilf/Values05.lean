import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0012 : (⟨0,0,1,2⟩ : Quad).A 12 = 4084 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1022 : (⟨1,0,2,2⟩ : Quad).A 12 = 4064995 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2013 : (⟨2,0,1,3⟩ : Quad).A 12 = 5399090 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0012
#print axioms a1022
#print axioms a2013
end Wilf.Quad

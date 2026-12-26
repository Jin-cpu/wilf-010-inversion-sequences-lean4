import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0010 : (⟨0,0,1,0⟩ : Quad).A 12 = 6890723 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1011 : (⟨1,0,1,1⟩ : Quad).A 12 = 6303056 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2011 : (⟨2,0,1,1⟩ : Quad).A 12 = 6521248 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0010
#print axioms a1011
#print axioms a2011
end Wilf.Quad

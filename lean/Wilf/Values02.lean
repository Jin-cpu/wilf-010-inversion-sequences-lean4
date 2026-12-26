import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0001 : (⟨0,0,0,1⟩ : Quad).A 12 = 812666 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1002 : (⟨1,0,0,2⟩ : Quad).A 12 = 4697007 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2001 : (⟨2,0,0,1⟩ : Quad).A 12 = 6468579 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0001
#print axioms a1002
#print axioms a2001
end Wilf.Quad

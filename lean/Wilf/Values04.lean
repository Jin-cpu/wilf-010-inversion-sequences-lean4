import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0011 : (⟨0,0,1,1⟩ : Quad).A 12 = 297829 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1012 : (⟨1,0,1,2⟩ : Quad).A 12 = 4766681 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a2012 : (⟨2,0,1,2⟩ : Quad).A 12 = 6624431 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0011
#print axioms a1012
#print axioms a2012
end Wilf.Quad

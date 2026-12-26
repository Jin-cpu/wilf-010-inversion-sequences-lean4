import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a1000 : (⟨1,0,0,0⟩ : Quad).A 12 = 6323876 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1302 : (⟨1,3,0,2⟩ : Quad).A 12 = 5948939 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a3120 : (⟨3,1,2,0⟩ : Quad).A 12 = 6757282 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a1000
#print axioms a1302
#print axioms a3120
end Wilf.Quad

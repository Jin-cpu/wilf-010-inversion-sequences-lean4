import Wilf.Patterns

/-! Kernel evaluation for three class representatives. -/
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem a0231 : (⟨0,2,3,1⟩ : Quad).A 12 = 2536077 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a1220 : (⟨1,2,2,0⟩ : Quad).A 12 = 5374913 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

theorem a3021 : (⟨3,0,2,1⟩ : Quad).A 12 = 6756082 := by
  rw [eval_eq _ (by decide)]
  decide +kernel

#print axioms a0231
#print axioms a1220
#print axioms a3021
end Wilf.Quad

import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2110 : List Nat := [156099,2373,886,421,66,0,101,0,0,6,1,0,5]
private def table2110 := Digits.packed (⟨2,1,1,0⟩ : Quad).test
private theorem value2110 :
    quick power table2110 9 1 0 0 0 0 0 0 = 5000000000000010000006000000000000000000101000000000000660000421000088600023730156099 := by decide +kernel

theorem h2110 : Correct ⟨2,1,1,0⟩ hist2110 :=
  correct_of_fast ⟨2,1,1,0⟩ hist2110 5000000000000010000006000000000000000000101000000000000660000421000088600023730156099 value2110
    (by decide +kernel) (by decide +kernel)

theorem d2110 : duo ⟨2,1,1,0⟩ = (2373,886) := h2110.duo_eq

def hist3120 : List Nat := [159315,469,156,9,9]
private def table3120 := Digits.packed (⟨3,1,2,0⟩ : Quad).test
private theorem value3120 :
    quick power table3120 9 1 0 0 0 0 0 0 = 90000009000015600004690159315 := by decide +kernel

theorem h3120 : Correct ⟨3,1,2,0⟩ hist3120 :=
  correct_of_fast ⟨3,1,2,0⟩ hist3120 90000009000015600004690159315 value3120
    (by decide +kernel) (by decide +kernel)

theorem d3120 : duo ⟨3,1,2,0⟩ = (469,156) := h3120.duo_eq

#print axioms h2110
#print axioms h3120
end Wilf.Occ

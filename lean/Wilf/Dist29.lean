import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2130 : List Nat := [151667,2924,3015,810,1092,51,312,16,71]
private def table2130 := Digits.packed (⟨2,1,3,0⟩ : Quad).test
private theorem value2130 :
    quick power table2130 9 1 0 0 0 0 0 0 = 7100000160000312000005100010920000810000301500029240151667 := by decide +kernel

theorem h2130 : Correct ⟨2,1,3,0⟩ hist2130 :=
  correct_of_fast ⟨2,1,3,0⟩ hist2130 7100000160000312000005100010920000810000301500029240151667 value2130
    (by decide +kernel) (by decide +kernel)

theorem d2130 : duo ⟨2,1,3,0⟩ = (2924,3015) := h2130.duo_eq

def hist3210 : List Nat := [159288,493,159,8,9,1]
private def table3210 := Digits.packed (⟨3,2,1,0⟩ : Quad).test
private theorem value3210 :
    quick power table3210 9 1 0 0 0 0 0 0 = 100000090000008000015900004930159288 := by decide +kernel

theorem h3210 : Correct ⟨3,2,1,0⟩ hist3210 :=
  correct_of_fast ⟨3,2,1,0⟩ hist3210 100000090000008000015900004930159288 value3210
    (by decide +kernel) (by decide +kernel)

theorem d3210 : duo ⟨3,2,1,0⟩ = (493,159) := h3210.duo_eq

#print axioms h2130
#print axioms h3210
end Wilf.Occ

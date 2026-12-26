import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2120 : List Nat := [156358,2201,1139,96,147,1,12,0,4]
private def table2120 := Digits.packed (⟨2,1,2,0⟩ : Quad).test
private theorem value2120 :
    quick power table2120 9 1 0 0 0 0 0 0 = 400000000000012000000100001470000096000113900022010156358 := by decide +kernel

theorem h2120 : Correct ⟨2,1,2,0⟩ hist2120 :=
  correct_of_fast ⟨2,1,2,0⟩ hist2120 400000000000012000000100001470000096000113900022010156358 value2120
    (by decide +kernel) (by decide +kernel)

theorem d2120 : duo ⟨2,1,2,0⟩ = (2201,1139) := h2120.duo_eq

def hist3201 : List Nat := [159288,492,159,10,9]
private def table3201 := Digits.packed (⟨3,2,0,1⟩ : Quad).test
private theorem value3201 :
    quick power table3201 9 1 0 0 0 0 0 0 = 90000010000015900004920159288 := by decide +kernel

theorem h3201 : Correct ⟨3,2,0,1⟩ hist3201 :=
  correct_of_fast ⟨3,2,0,1⟩ hist3201 90000010000015900004920159288 value3201
    (by decide +kernel) (by decide +kernel)

theorem d3201 : duo ⟨3,2,0,1⟩ = (492,159) := h3201.duo_eq

#print axioms h2120
#print axioms h3201
end Wilf.Occ

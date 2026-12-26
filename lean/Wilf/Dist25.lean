import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2101 : List Nat := [157506,1247,857,138,175,1,27,0,7]
private def table2101 := Digits.packed (⟨2,1,0,1⟩ : Quad).test
private theorem value2101 :
    quick power table2101 9 1 0 0 0 0 0 0 = 700000000000027000000100001750000138000085700012470157506 := by decide +kernel

theorem h2101 : Correct ⟨2,1,0,1⟩ hist2101 :=
  correct_of_fast ⟨2,1,0,1⟩ hist2101 700000000000027000000100001750000138000085700012470157506 value2101
    (by decide +kernel) (by decide +kernel)

theorem d2101 : duo ⟨2,1,0,1⟩ = (1247,857) := h2101.duo_eq

def hist3021 : List Nat := [159314,471,155,9,9]
private def table3021 := Digits.packed (⟨3,0,2,1⟩ : Quad).test
private theorem value3021 :
    quick power table3021 9 1 0 0 0 0 0 0 = 90000009000015500004710159314 := by decide +kernel

theorem h3021 : Correct ⟨3,0,2,1⟩ hist3021 :=
  correct_of_fast ⟨3,0,2,1⟩ hist3021 90000009000015500004710159314 value3021
    (by decide +kernel) (by decide +kernel)

theorem d3021 : duo ⟨3,0,2,1⟩ = (471,155) := h3021.duo_eq

#print axioms h2101
#print axioms h3021
end Wilf.Occ

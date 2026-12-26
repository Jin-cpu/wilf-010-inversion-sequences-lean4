import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2021 : List Nat := [156358,2200,1140,97,146,1,12,0,4]
private def table2021 := Digits.packed (⟨2,0,2,1⟩ : Quad).test
private theorem value2021 :
    quick power table2021 9 1 0 0 0 0 0 0 = 400000000000012000000100001460000097000114000022000156358 := by decide +kernel

theorem h2021 : Correct ⟨2,0,2,1⟩ hist2021 :=
  correct_of_fast ⟨2,0,2,1⟩ hist2021 400000000000012000000100001460000097000114000022000156358 value2021
    (by decide +kernel) (by decide +kernel)

theorem d2021 : duo ⟨2,0,2,1⟩ = (2200,1140) := h2021.duo_eq

def hist2301 : List Nat := [155536,2116,1364,401,251,132,93,13,23,13,13,0,3]
private def table2301 := Digits.packed (⟨2,3,0,1⟩ : Quad).test
private theorem value2301 :
    quick power table2301 9 1 0 0 0 0 0 0 = 3000000000000130000013000002300000130000093000013200002510000401000136400021160155536 := by decide +kernel

theorem h2301 : Correct ⟨2,3,0,1⟩ hist2301 :=
  correct_of_fast ⟨2,3,0,1⟩ hist2301 3000000000000130000013000002300000130000093000013200002510000401000136400021160155536 value2301
    (by decide +kernel) (by decide +kernel)

theorem d2301 : duo ⟨2,3,0,1⟩ = (2116,1364) := h2301.duo_eq

#print axioms h2021
#print axioms h2301
end Wilf.Occ

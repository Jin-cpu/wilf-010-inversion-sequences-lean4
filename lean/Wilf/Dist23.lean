import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2031 : List Nat := [151667,2805,3111,866,1115,30,295,0,69]
private def table2031 := Digits.packed (⟨2,0,3,1⟩ : Quad).test
private theorem value2031 :
    quick power table2031 9 1 0 0 0 0 0 0 = 6900000000000295000003000011150000866000311100028050151667 := by decide +kernel

theorem h2031 : Correct ⟨2,0,3,1⟩ hist2031 :=
  correct_of_fast ⟨2,0,3,1⟩ hist2031 6900000000000295000003000011150000866000311100028050151667 value2031
    (by decide +kernel) (by decide +kernel)

theorem d2031 : duo ⟨2,0,3,1⟩ = (2805,3111) := h2031.duo_eq

def hist2310 : List Nat := [155536,2116,1365,403,247,131,96,11,23,14,13,0,3]
private def table2310 := Digits.packed (⟨2,3,1,0⟩ : Quad).test
private theorem value2310 :
    quick power table2310 9 1 0 0 0 0 0 0 = 3000000000000130000014000002300000110000096000013100002470000403000136500021160155536 := by decide +kernel

theorem h2310 : Correct ⟨2,3,1,0⟩ hist2310 :=
  correct_of_fast ⟨2,3,1,0⟩ hist2310 3000000000000130000014000002300000110000096000013100002470000403000136500021160155536 value2310
    (by decide +kernel) (by decide +kernel)

theorem d2310 : duo ⟨2,3,1,0⟩ = (2116,1365) := h2310.duo_eq

#print axioms h2031
#print axioms h2310
end Wilf.Occ

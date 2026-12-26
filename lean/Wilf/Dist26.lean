import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2103 : List Nat := [146307,3968,4942,1690,2143,89,634,24,161]
private def table2103 := Digits.packed (⟨2,1,0,3⟩ : Quad).test
private theorem value2103 :
    quick power table2103 9 1 0 0 0 0 0 0 = 16100000240000634000008900021430001690000494200039680146307 := by decide +kernel

theorem h2103 : Correct ⟨2,1,0,3⟩ hist2103 :=
  correct_of_fast ⟨2,1,0,3⟩ hist2103 16100000240000634000008900021430001690000494200039680146307 value2103
    (by decide +kernel) (by decide +kernel)

theorem d2103 : duo ⟨2,1,0,3⟩ = (3968,4942) := h2103.duo_eq

def hist3102 : List Nat := [159287,493,160,9,9]
private def table3102 := Digits.packed (⟨3,1,0,2⟩ : Quad).test
private theorem value3102 :
    quick power table3102 9 1 0 0 0 0 0 0 = 90000009000016000004930159287 := by decide +kernel

theorem h3102 : Correct ⟨3,1,0,2⟩ hist3102 :=
  correct_of_fast ⟨3,1,0,2⟩ hist3102 90000009000016000004930159287 value3102
    (by decide +kernel) (by decide +kernel)

theorem d3102 : duo ⟨3,1,0,2⟩ = (493,160) := h3102.duo_eq

#print axioms h2103
#print axioms h3102
end Wilf.Occ

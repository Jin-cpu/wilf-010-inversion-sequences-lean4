import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2100 : List Nat := [156557,2042,786,397,67,4,92,0,0,7,1,0,5]
private def table2100 := Digits.packed (⟨2,1,0,0⟩ : Quad).test
private theorem value2100 :
    quick power table2100 9 1 0 0 0 0 0 0 = 5000000000000010000007000000000000000000092000000400000670000397000078600020420156557 := by decide +kernel

theorem h2100 : Correct ⟨2,1,0,0⟩ hist2100 :=
  correct_of_fast ⟨2,1,0,0⟩ hist2100 5000000000000010000007000000000000000000092000000400000670000397000078600020420156557 value2100
    (by decide +kernel) (by decide +kernel)

theorem d2100 : duo ⟨2,1,0,0⟩ = (2042,786) := h2100.duo_eq

def hist3012 : List Nat := [159288,492,160,8,10]
private def table3012 := Digits.packed (⟨3,0,1,2⟩ : Quad).test
private theorem value3012 :
    quick power table3012 9 1 0 0 0 0 0 0 = 100000008000016000004920159288 := by decide +kernel

theorem h3012 : Correct ⟨3,0,1,2⟩ hist3012 :=
  correct_of_fast ⟨3,0,1,2⟩ hist3012 100000008000016000004920159288 value3012
    (by decide +kernel) (by decide +kernel)

theorem d3012 : duo ⟨3,0,1,2⟩ = (492,160) := h3012.duo_eq

#print axioms h2100
#print axioms h3012
end Wilf.Occ

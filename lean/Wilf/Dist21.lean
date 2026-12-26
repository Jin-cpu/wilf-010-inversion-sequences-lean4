import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2013 : List Nat := [146307,3951,4892,1767,2136,97,663,4,141]
private def table2013 := Digits.packed (⟨2,0,1,3⟩ : Quad).test
private theorem value2013 :
    quick power table2013 9 1 0 0 0 0 0 0 = 14100000040000663000009700021360001767000489200039510146307 := by decide +kernel

theorem h2013 : Correct ⟨2,0,1,3⟩ hist2013 :=
  correct_of_fast ⟨2,0,1,3⟩ hist2013 14100000040000663000009700021360001767000489200039510146307 value2013
    (by decide +kernel) (by decide +kernel)

theorem d2013 : duo ⟨2,0,1,3⟩ = (3951,4892) := h2013.duo_eq

def hist2210 : List Nat := [155267,3286,800,467,42,3,86,0,0,3,1,0,3]
private def table2210 := Digits.packed (⟨2,2,1,0⟩ : Quad).test
private theorem value2210 :
    quick power table2210 9 1 0 0 0 0 0 0 = 3000000000000010000003000000000000000000086000000300000420000467000080000032860155267 := by decide +kernel

theorem h2210 : Correct ⟨2,2,1,0⟩ hist2210 :=
  correct_of_fast ⟨2,2,1,0⟩ hist2210 3000000000000010000003000000000000000000086000000300000420000467000080000032860155267 value2210
    (by decide +kernel) (by decide +kernel)

theorem d2210 : duo ⟨2,2,1,0⟩ = (3286,800) := h2210.duo_eq

#print axioms h2013
#print axioms h2210
end Wilf.Occ

import Wilf.Polynomial

namespace Wilf.Occ
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def hist2201 : List Nat := [155267,3285,801,467,42,4,85,0,0,3,1,0,3]
private def table2201 := Digits.packed (⟨2,2,0,1⟩ : Quad).test
private theorem value2201 :
    quick power table2201 9 1 0 0 0 0 0 0 = 3000000000000010000003000000000000000000085000000400000420000467000080100032850155267 := by decide +kernel

theorem h2201 : Correct ⟨2,2,0,1⟩ hist2201 :=
  correct_of_fast ⟨2,2,0,1⟩ hist2201 3000000000000010000003000000000000000000085000000400000420000467000080100032850155267 value2201
    (by decide +kernel) (by decide +kernel)

theorem d2201 : duo ⟨2,2,0,1⟩ = (3285,801) := h2201.duo_eq

#print axioms h2201
end Wilf.Occ

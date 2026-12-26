import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0112 : (range 12).map (⟨0,1,1,2⟩ : Quad).eval =
    [1,1,2,5,13,37,114,379,1353,5173,21118,91781] := by decide +kernel

theorem pre1032 : (range 12).map (⟨1,0,3,2⟩ : Quad).eval =
    [1,1,2,5,15,53,214,955,4580,23132,121383,655899] := by decide +kernel

theorem pre1012 : (range 12).map (⟨1,0,1,2⟩ : Quad).eval =
    [1,1,2,5,15,53,212,936,4497,23292,129147,762265] := by decide +kernel

theorem pre1320 : (range 12).map (⟨1,3,2,0⟩ : Quad).eval =
    [1,1,2,5,15,53,215,977,4875,26304,151686,926390] := by decide +kernel

theorem pre2110 : (range 12).map (⟨2,1,1,0⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4899,26664,156099,975211] := by decide +kernel

theorem pre3012 : (range 12).map (⟨3,0,1,2⟩ : Quad).eval =
    [1,1,2,5,15,53,215,979,4921,26958,159288,1006469] := by decide +kernel

#print axioms pre0112
#print axioms pre1032
#print axioms pre1012
#print axioms pre1320
#print axioms pre2110
#print axioms pre3012
end Wilf.Quad

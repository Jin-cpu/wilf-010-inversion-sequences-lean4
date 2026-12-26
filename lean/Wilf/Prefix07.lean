import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0001 : (range 12).map (⟨0,0,0,1⟩ : Quad).eval =
    [1,1,2,5,12,34,110,394,1549,6648,30830,153285] := by decide +kernel

theorem pre0000 : (range 12).map (⟨0,0,0,0⟩ : Quad).eval =
    [1,1,2,5,14,47,181,776,3650,18652,102748,606078] := by decide +kernel

theorem pre1220 : (range 12).map (⟨1,2,2,0⟩ : Quad).eval =
    [1,1,2,5,15,53,214,962,4727,25053,141804,850634] := by decide +kernel

theorem pre1200 : (range 12).map (⟨1,2,0,0⟩ : Quad).eval =
    [1,1,2,5,15,53,214,964,4767,25581,147686,911038] := by decide +kernel

theorem pre2021 : (range 12).map (⟨2,0,2,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4900,26684,156358,978043] := by decide +kernel

theorem pre3120 : (range 12).map (⟨3,1,2,0⟩ : Quad).eval =
    [1,1,2,5,15,53,215,979,4921,26959,159315,1006916] := by decide +kernel

#print axioms pre0001
#print axioms pre0000
#print axioms pre1220
#print axioms pre1200
#print axioms pre2021
#print axioms pre3120
end Wilf.Quad

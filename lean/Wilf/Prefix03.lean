import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0021 : (range 12).map (⟨0,0,2,1⟩ : Quad).eval =
    [1,1,2,5,14,42,132,429,1430,4862,16796,58786] := by decide +kernel

theorem pre0221 : (range 12).map (⟨0,2,2,1⟩ : Quad).eval =
    [1,1,2,5,15,52,201,847,3836,18489,94153,503775] := by decide +kernel

theorem pre1120 : (range 12).map (⟨1,1,2,0⟩ : Quad).eval =
    [1,1,2,5,15,53,213,947,4574,23707,130671,760682] := by decide +kernel

theorem pre2130 : (range 12).map (⟨2,1,3,0⟩ : Quad).eval =
    [1,1,2,5,15,53,215,977,4875,26303,151667,926150] := by decide +kernel

theorem pre2201 : (range 12).map (⟨2,2,0,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4897,26612,155267,964381] := by decide +kernel

theorem pre3102 : (range 12).map (⟨3,1,0,2⟩ : Quad).eval =
    [1,1,2,5,15,53,215,979,4921,26958,159287,1006423] := by decide +kernel

#print axioms pre0021
#print axioms pre0221
#print axioms pre1120
#print axioms pre2130
#print axioms pre2201
#print axioms pre3102
end Wilf.Quad

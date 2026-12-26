import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0011 : (range 12).map (⟨0,0,1,1⟩ : Quad).eval =
    [1,1,2,5,13,35,100,309,1041,3821,15198,65061] := by decide +kernel

theorem pre0111 : (range 12).map (⟨0,1,1,1⟩ : Quad).eval =
    [1,1,2,5,14,46,172,718,3300,16512,89148,515659] := by decide +kernel

theorem pre1002 : (range 12).map (⟨1,0,0,2⟩ : Quad).eval =
    [1,1,2,5,15,53,212,935,4483,23156,128006,753260] := by decide +kernel

theorem pre2031 : (range 12).map (⟨2,0,3,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,977,4875,26303,151667,926158] := by decide +kernel

theorem pre2301 : (range 12).map (⟨2,3,0,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4898,26633,155536,967116] := by decide +kernel

theorem pre3201 : (range 12).map (⟨3,2,0,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,979,4921,26958,159288,1006469] := by decide +kernel

#print axioms pre0011
#print axioms pre0111
#print axioms pre1002
#print axioms pre2031
#print axioms pre2301
#print axioms pre3201
end Wilf.Quad

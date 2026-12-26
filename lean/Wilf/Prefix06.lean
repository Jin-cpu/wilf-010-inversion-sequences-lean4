import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0213 : (range 12).map (⟨0,2,1,3⟩ : Quad).eval =
    [1,1,2,5,15,51,186,707,2763,11024,44714,183830] := by decide +kernel

theorem pre1102 : (range 12).map (⟨1,1,0,2⟩ : Quad).eval =
    [1,1,2,5,15,53,212,928,4362,21770,114496,631077] := by decide +kernel

theorem pre1230 : (range 12).map (⟨1,2,3,0⟩ : Quad).eval =
    [1,1,2,5,15,53,214,961,4703,24720,138102,813649] := by decide +kernel

theorem pre1302 : (range 12).map (⟨1,3,0,2⟩ : Quad).eval =
    [1,1,2,5,15,53,215,977,4875,26304,151686,926392] := by decide +kernel

theorem pre2001 : (range 12).map (⟨2,0,0,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4899,26665,156129,975764] := by decide +kernel

theorem pre3021 : (range 12).map (⟨3,0,2,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,979,4921,26959,159314,1006870] := by decide +kernel

#print axioms pre0213
#print axioms pre1102
#print axioms pre1230
#print axioms pre1302
#print axioms pre2001
#print axioms pre3021
end Wilf.Quad

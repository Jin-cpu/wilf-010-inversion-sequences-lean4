import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0123 : (range 12).map (⟨0,1,2,3⟩ : Quad).eval =
    [1,1,2,5,14,42,129,400,1246,3894,12204,38346] := by decide +kernel

theorem pre0231 : (range 12).map (⟨0,2,3,1⟩ : Quad).eval =
    [1,1,2,5,15,52,201,845,3801,18089,90316,470010] := by decide +kernel

theorem pre0312 : (range 12).map (⟨0,3,1,2⟩ : Quad).eval =
    [1,1,2,5,15,53,214,958,4650,24103,131974,757011] := by decide +kernel

theorem pre1202 : (range 12).map (⟨1,2,0,2⟩ : Quad).eval =
    [1,1,2,5,15,53,214,964,4764,25522,146907,902262] := by decide +kernel

theorem pre1000 : (range 12).map (⟨1,0,0,0⟩ : Quad).eval =
    [1,1,2,5,15,53,214,966,4802,25988,151753,949283] := by decide +kernel

theorem pre2101 : (range 12).map (⟨2,1,0,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4903,26758,157506,992703] := by decide +kernel

#print axioms pre0123
#print axioms pre0231
#print axioms pre0312
#print axioms pre1202
#print axioms pre1000
#print axioms pre2101
end Wilf.Quad

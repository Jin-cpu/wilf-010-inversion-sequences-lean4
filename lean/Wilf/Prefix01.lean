import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0012 : (range 12).map (⟨0,0,1,2⟩ : Quad).eval =
    [1,1,2,5,12,27,58,121,248,503,1014,2037] := by decide +kernel

theorem pre1023 : (range 12).map (⟨1,0,2,3⟩ : Quad).eval =
    [1,1,2,5,15,53,212,920,4202,19835,95802,470859] := by decide +kernel

theorem pre0211 : (range 12).map (⟨0,2,1,1⟩ : Quad).eval =
    [1,1,2,5,15,52,203,877,4140,21147,115975,678570] := by decide +kernel

theorem pre1110 : (range 12).map (⟨1,1,1,0⟩ : Quad).eval =
    [1,1,2,5,15,53,214,963,4748,25338,145042,884453] := by decide +kernel

theorem pre1011 : (range 12).map (⟨1,0,1,1⟩ : Quad).eval =
    [1,1,2,5,15,53,214,966,4801,25971,151552,947187] := by decide +kernel

theorem pre2012 : (range 12).map (⟨2,0,1,2⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4902,26737,157221,989434] := by decide +kernel

#print axioms pre0012
#print axioms pre1023
#print axioms pre0211
#print axioms pre1110
#print axioms pre1011
#print axioms pre2012
end Wilf.Quad

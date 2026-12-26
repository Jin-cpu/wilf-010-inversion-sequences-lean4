import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0132 : (range 12).map (⟨0,1,3,2⟩ : Quad).eval =
    [1,1,2,5,15,51,188,731,2950,12235,51822,223191] := by decide +kernel

theorem pre1203 : (range 12).map (⟨1,2,0,3⟩ : Quad).eval =
    [1,1,2,5,15,53,213,943,4496,22736,120723,668311] := by decide +kernel

theorem pre2013 : (range 12).map (⟨2,0,1,3⟩ : Quad).eval =
    [1,1,2,5,15,53,215,976,4846,25853,146307,870115] := by decide +kernel

theorem pre1100 : (range 12).map (⟨1,1,0,0⟩ : Quad).eval =
    [1,1,2,5,15,53,214,964,4768,25596,147827,912109] := by decide +kernel

theorem pre2011 : (range 12).map (⟨2,0,1,1⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4900,26689,156495,980370] := by decide +kernel

theorem pre0010 : (range 12).map (⟨0,0,1,0⟩ : Quad).eval =
    [1,1,2,5,15,53,215,979,4922,26992,159958,1016784] := by decide +kernel

#print axioms pre0132
#print axioms pre1203
#print axioms pre2013
#print axioms pre1100
#print axioms pre2011
#print axioms pre0010
end Wilf.Quad

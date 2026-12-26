import Wilf.Patterns

namespace Wilf.Quad
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pre0122 : (range 12).map (⟨0,1,2,2⟩ : Quad).eval =
    [1,1,2,5,14,44,152,571,2315,10072,46791,231091] := by decide +kernel

theorem pre1022 : (range 12).map (⟨1,0,2,2⟩ : Quad).eval =
    [1,1,2,5,15,53,213,943,4502,22869,122596,690063] := by decide +kernel

theorem pre2103 : (range 12).map (⟨2,1,0,3⟩ : Quad).eval =
    [1,1,2,5,15,53,215,976,4846,25853,146307,870118] := by decide +kernel

theorem pre1001 : (range 12).map (⟨1,0,0,1⟩ : Quad).eval =
    [1,1,2,5,15,53,214,966,4800,25953,151330,944799] := by decide +kernel

theorem pre2100 : (range 12).map (⟨2,1,0,0⟩ : Quad).eval =
    [1,1,2,5,15,53,215,978,4900,26691,156557,981533] := by decide +kernel

#print axioms pre0122
#print axioms pre1022
#print axioms pre2103
#print axioms pre1001
#print axioms pre2100
end Wilf.Quad

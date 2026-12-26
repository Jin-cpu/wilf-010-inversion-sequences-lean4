import Wilf.StrongTable
import Wilf.Dist01
import Wilf.Dist02
import Wilf.Dist03
import Wilf.Dist04
import Wilf.Dist05
import Wilf.Dist06
import Wilf.Dist07
import Wilf.Dist08
import Wilf.Dist09
import Wilf.Dist10
import Wilf.Dist11
import Wilf.Dist12
import Wilf.Dist13
import Wilf.Dist14
import Wilf.Dist15
import Wilf.Dist16
import Wilf.Dist17
import Wilf.Dist18
import Wilf.Dist19
import Wilf.Dist20
import Wilf.Dist21
import Wilf.Dist22
import Wilf.Dist23
import Wilf.Dist24
import Wilf.Dist25
import Wilf.Dist26
import Wilf.Dist27
import Wilf.Dist28
import Wilf.Dist29
import Wilf.Dist30

namespace Wilf.Quad
open List Occ

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sChecked : SChecked sRows := by
  unfold sRows
  refine .cons (.red d0010 (by decide) (by decide +kernel)) ?_
  refine .cons (.single d0213) ?_
  refine .cons (.single d0112) ?_
  refine .cons (.single d0123) ?_
  refine .cons (.single d0012) ?_
  refine .cons (.single d0132) ?_
  refine .cons (.single d0231) ?_
  refine .cons (.single d0321) ?_
  refine .cons (.single d0312) ?_
  refine .cons (.single d3120) ?_
  refine .cons (.single d3021) ?_
  refine .cons (.single d3201) ?_
  refine .cons (.single d3012) ?_
  refine .cons (.single d3210) ?_
  refine .cons (.single d3102) ?_
  refine .cons (.single d0211) ?_
  refine .cons (.single d0212) ?_
  refine .cons (.single d0122) ?_
  refine .cons (.single d2101) ?_
  refine .cons (.single d0221) ?_
  refine .cons (.pair d2012 strong2012) ?_
  refine .cons (.single d2100) ?_
  refine .cons (.single d2011) ?_
  refine .cons (.single d2021) ?_
  refine .cons (.single d2120) ?_
  refine .cons (.single d2001) ?_
  refine .cons (.single d2301) ?_
  refine .cons (.single d2310) ?_
  refine .cons (.single d2110) ?_
  refine .cons (.single d1302) ?_
  refine .cons (.single d1320) ?_
  refine .cons (.single d2201) ?_
  refine .cons (.single d2210) ?_
  refine .cons (.single d0001) ?_
  refine .cons (.single d2031) ?_
  refine .cons (.single d0021) ?_
  refine .cons (.single d2130) ?_
  refine .cons (.single d1000) ?_
  refine .cons (.pair d1011 strong1101.symm) ?_
  refine .cons (.single d1200) ?_
  refine .cons (.single d1202) ?_
  refine .cons (.single d1001) ?_
  refine .cons (.single d2013) ?_
  refine .cons (.single d2103) ?_
  refine .cons (.single d1002) ?_
  refine .cons (.single d1230) ?_
  refine .cons (.single d0011) ?_
  refine .cons (.single d1012) ?_
  refine .cons (.single d1100) ?_
  refine .cons (.single d1203) ?_
  refine .cons (.single d1220) ?_
  refine .cons (.single d0111) ?_
  refine .cons (.single d1110) ?_
  refine .cons (.single d1032) ?_
  refine .cons (.single d1023) ?_
  refine .cons (.single d1120) ?_
  refine .cons (.single d1102) ?_
  refine .cons (.single d1022) ?_
  refine .cons (.single d0000) ?_
  exact .nil

#print axioms sChecked
end Wilf.Quad

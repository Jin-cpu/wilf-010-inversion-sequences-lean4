import Wilf.Table
import Wilf.Eight
import Wilf.Minimum
import Wilf.Values01
import Wilf.Values02
import Wilf.Values03
import Wilf.Values04
import Wilf.Values05
import Wilf.Values06
import Wilf.Values07
import Wilf.Values08
import Wilf.Values09
import Wilf.Values10
import Wilf.Values11
import Wilf.Values12
import Wilf.Values13
import Wilf.Values14
import Wilf.Values15
import Wilf.Values16
import Wilf.Values17

namespace Wilf.Quad
open List

def Row.Valid (r : Row) : Prop :=
  r.rep.A 12 = r.value ∧ ∀ p ∈ r.extra, p.WilfEq r.rep

namespace Row.Valid
variable {p q : Quad} {n : Nat} {more : List Quad}

theorem single (h : p.A 12 = n) : Valid ⟨p,[],n⟩ :=
  ⟨h,fun _ m => by simp at m⟩

theorem pair (h : p.A 12 = n) (e : p.WilfEq q) : Valid ⟨p,[q],n⟩ := by
  refine ⟨h,?_⟩
  intro t m
  obtain rfl := mem_singleton.mp m
  exact e.symm

theorem red (h : p.A 12 = n) (a : p.Has010)
    (k : (more.all fun v => decide v.Has010) = true) : Valid ⟨p,more,n⟩ :=
  ⟨h,fun v m => redundant_eq (of_decide_eq_true (all_eq_true.mp k v m)) a⟩

end Row.Valid

inductive Certified : List Row → Prop where
  | nil : Certified []
  | cons {r : Row} {rs : List Row} : r.Valid → Certified rs → Certified (r :: rs)

theorem Certified.get {rs} (h : Certified rs) : ∀ r ∈ rs, Row.Valid r := by
  induction h with
  | nil => simp
  | cons f _ ih =>
    intro t m
    rcases mem_cons.mp m with rfl|k
    · exact f
    · exact ih _ k

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem all_rows : Certified rows := by
  unfold rows
  refine .cons (.single a0012) ?_
  refine .cons (.single a0123) ?_
  refine .cons (.single a0021) ?_
  refine .cons (.single a0011) ?_
  refine .cons (.single a0112) ?_
  refine .cons (.single a0213) ?_
  refine .cons (.single a0001) ?_
  refine .cons (.single a0132) ?_
  refine .cons (.single a0122) ?_
  refine .cons (.single a1023) ?_
  refine .cons (.single a0231) ?_
  refine .cons (.single a0221) ?_
  refine .cons (.single a0111) ?_
  refine .cons (.single a1032) ?_
  refine .cons (.single a1102) ?_
  refine .cons (.single a0000) ?_
  refine .cons (.single a1203) ?_
  refine .cons (.single a1022) ?_
  refine .cons (.pair a0211 eq0211) ?_
  refine .cons (.pair a0312 eq0312) ?_
  refine .cons (.single a1120) ?_
  refine .cons (.single a1002) ?_
  refine .cons (.single a1012) ?_
  refine .cons (.single a1230) ?_
  refine .cons (.single a1220) ?_
  refine .cons (.single a2013) ?_
  refine .cons (.single a2103) ?_
  refine .cons (.single a1110) ?_
  refine .cons (.single a1202) ?_
  refine .cons (.single a2130) ?_
  refine .cons (.single a2031) ?_
  refine .cons (.single a1320) ?_
  refine .cons (.single a1302) ?_
  refine .cons (.single a1200) ?_
  refine .cons (.single a1100) ?_
  refine .cons (.single a1001) ?_
  refine .cons (.pair a1011 eq1101.symm) ?_
  refine .cons (.single a1000) ?_
  refine .cons (.pair a2201 eq2201) ?_
  refine .cons (.pair a2301 eq2301) ?_
  refine .cons (.single a2110) ?_
  refine .cons (.single a2001) ?_
  refine .cons (.pair a2021 eq2021) ?_
  refine .cons (.single a2011) ?_
  refine .cons (.single a2100) ?_
  refine .cons (.pair a2012 eq2012) ?_
  refine .cons (.single a2101) ?_
  refine .cons (.single a3102) ?_
  refine .cons (.pair a3201 eq3201) ?_
  refine .cons (.single a3012) ?_
  refine .cons (.single a3021) ?_
  refine .cons (.single a3120) ?_
  refine .cons (.red a0010 (by decide) (by decide +kernel)) ?_
  exact .nil

#print axioms all_rows
end Wilf.Quad

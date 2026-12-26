import Wilf.StrongPairs
import Wilf.Table
import Wilf.MultiEngine

namespace Wilf.Quad
open List Occ

structure SRow where
  rep : Quad
  extra : List Quad
  n1 : Nat
  n2 : Nat
  deriving DecidableEq, Repr

def SRow.group (r : SRow) := r.rep :: r.extra
def SRow.code (r : SRow) := 2*r.n1+r.n2

def sRows : List SRow :=
  [⟨⟨0,0,1,0⟩,[⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,2,0,1⟩,⟨0,2,1,0⟩,⟨1,0,1,0⟩,⟨1,0,2,0⟩,⟨1,0,2,1⟩,⟨1,2,0,1⟩,⟨1,2,1,0⟩,⟨2,0,1,0⟩],0,0⟩,
   ⟨⟨0,2,1,3⟩,[],0,8⟩,
   ⟨⟨0,1,1,2⟩,[],0,10⟩,
   ⟨⟨0,1,2,3⟩,[],0,18⟩,
   ⟨⟨0,0,1,2⟩,[],15,36⟩,
   ⟨⟨0,1,3,2⟩,[],0,594⟩,
   ⟨⟨0,2,3,1⟩,[],0,644⟩,
   ⟨⟨0,3,2,1⟩,[],0,762⟩,
   ⟨⟨0,3,1,2⟩,[],0,767⟩,
   ⟨⟨3,1,2,0⟩,[],469,156⟩,
   ⟨⟨3,0,2,1⟩,[],471,155⟩,
   ⟨⟨3,2,0,1⟩,[],492,159⟩,
   ⟨⟨3,0,1,2⟩,[],492,160⟩,
   ⟨⟨3,2,1,0⟩,[],493,159⟩,
   ⟨⟨3,1,0,2⟩,[],493,160⟩,
   ⟨⟨0,2,1,1⟩,[],0,1915⟩,
   ⟨⟨0,2,1,2⟩,[],0,2152⟩,
   ⟨⟨0,1,2,2⟩,[],64,2389⟩,
   ⟨⟨2,1,0,1⟩,[],1247,857⟩,
   ⟨⟨0,2,2,1⟩,[],0,3897⟩,
   ⟨⟨2,0,1,2⟩,[⟨2,1,0,2⟩],1664,830⟩,
   ⟨⟨2,1,0,0⟩,[],2042,786⟩,
   ⟨⟨2,0,1,1⟩,[],2093,821⟩,
   ⟨⟨2,0,2,1⟩,[],2200,1140⟩,
   ⟨⟨2,1,2,0⟩,[],2201,1139⟩,
   ⟨⟨2,0,0,1⟩,[],2354,869⟩,
   ⟨⟨2,3,0,1⟩,[],2116,1364⟩,
   ⟨⟨2,3,1,0⟩,[],2116,1365⟩,
   ⟨⟨2,1,1,0⟩,[],2373,886⟩,
   ⟨⟨1,3,0,2⟩,[],1702,2665⟩,
   ⟨⟨1,3,2,0⟩,[],1777,2658⟩,
   ⟨⟨2,2,0,1⟩,[],3285,801⟩,
   ⟨⟨2,2,1,0⟩,[],3286,800⟩,
   ⟨⟨0,0,0,1⟩,[],2397,3001⟩,
   ⟨⟨2,0,3,1⟩,[],2805,3111⟩,
   ⟨⟨0,0,2,1⟩,[],2047,4642⟩,
   ⟨⟨2,1,3,0⟩,[],2924,3015⟩,
   ⟨⟨1,0,0,0⟩,[],4340,1669⟩,
   ⟨⟨1,0,1,1⟩,[⟨1,1,0,1⟩],4646,1920⟩,
   ⟨⟨1,2,0,0⟩,[],4335,2613⟩,
   ⟨⟨1,2,0,2⟩,[],3617,4509⟩,
   ⟨⟨1,0,0,1⟩,[],5095,1780⟩,
   ⟨⟨2,0,1,3⟩,[],3951,4892⟩,
   ⟨⟨2,1,0,3⟩,[],3968,4942⟩,
   ⟨⟨1,0,0,2⟩,[],4270,5809⟩,
   ⟨⟨1,2,3,0⟩,[],4654,6144⟩,
   ⟨⟨0,0,1,1⟩,[],7016,1824⟩,
   ⟨⟨1,0,1,2⟩,[],4545,7153⟩,
   ⟨⟨1,1,0,0⟩,[],8061,504⟩,
   ⟨⟨1,2,0,3⟩,[],4512,7935⟩,
   ⟨⟨1,2,2,0⟩,[],6268,5355⟩,
   ⟨⟨0,1,1,1⟩,[],5528,10760⟩,
   ⟨⟨1,1,1,0⟩,[],10009,2224⟩,
   ⟨⟨1,0,3,2⟩,[],6423,10335⟩,
   ⟨⟨1,0,2,3⟩,[],6657,11348⟩,
   ⟨⟨1,1,2,0⟩,[],9069,7135⟩,
   ⟨⟨1,1,0,2⟩,[],8335,9908⟩,
   ⟨⟨1,0,2,2⟩,[],10824,11083⟩,
   ⟨⟨0,0,0,0⟩,[],39587,769⟩]

def sFlat := sRows.flatMap SRow.group
def sKeys := sRows.map SRow.code
def sSize (n : Nat) := (sRows.filter fun r => r.group.length == n).length

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sSizes : sRows.length = 59 ∧ sFlat.length = 75 ∧
    sSize 1 = 56 ∧ sSize 2 = 2 ∧ sSize 15 = 1 := by decide +kernel
theorem sDistinct : sKeys.Nodup := by decide +kernel
theorem sNoRepeat : sFlat.Nodup := by decide +kernel
theorem sStd : sFlat.all standardB = true := by decide +kernel
theorem sCoverage (p : Quad) : p ∈ sFlat ↔ p.Standard := by
  have sub : sFlat ⊆ standards := by
    intro q m
    exact all_standard.mpr (standardB_iff.mp (all_eq_true.mp sStd q m))
  constructor
  · exact fun m => all_standard.mp (sub m)
  · intro h
    apply Classical.byContradiction
    intro n
    have longer := nodup_cons.mpr ⟨n,sNoRepeat⟩
    have a : p :: sFlat ⊆ standards := by
      intro i k
      rcases mem_cons.mp k with rfl|m
      · exact all_standard.mpr h
      · exact sub m
    have le := longer.length_le_of_subset a
    rw [length_cons,sSizes.2.1,standards_size.2] at le
    omega

def SRow.Valid (r : SRow) : Prop :=
  duo r.rep = (r.n1,r.n2) ∧ ∀ p ∈ r.extra, p.StrongEq r.rep

namespace SRow.Valid
variable {p q : Quad} {i j : Nat} {more : List Quad}

theorem single (h : duo p = (i,j)) : Valid ⟨p,[],i,j⟩ :=
  ⟨h,fun _ m => by simp at m⟩

theorem pair (h : duo p = (i,j)) (e : p.StrongEq q) : Valid ⟨p,[q],i,j⟩ := by
  refine ⟨h,?_⟩
  intro t m
  obtain rfl := mem_singleton.mp m
  exact e.symm

theorem red (h : duo p = (i,j)) (a : p.Has010)
    (k : (more.all fun v => decide v.Has010) = true) : Valid ⟨p,more,i,j⟩ :=
  ⟨h,fun v m => strong_red (of_decide_eq_true (all_eq_true.mp k v m)) a⟩

end SRow.Valid

inductive SChecked : List SRow → Prop where
  | nil : SChecked []
  | cons {r : SRow} {rs : List SRow} : r.Valid → SChecked rs → SChecked (r :: rs)

theorem SChecked.get {rs} (h : SChecked rs) : ∀ r ∈ rs, SRow.Valid r := by
  induction h with
  | nil => simp
  | cons f _ ih =>
    intro t m
    rcases mem_cons.mp m with rfl|k
    · exact f
    · exact ih _ k

end Wilf.Quad

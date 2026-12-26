import Wilf.StrongClass
import Wilf.Growth

/-! A full polynomial for each representative, ordered by its leading
coefficients, starting with the lowest degree. No row is an assumption. -/
namespace Wilf.Polys
open List Quad Occ Moments

def entries : List (Quad × List Nat) :=
  [(⟨0,0,1,0⟩,hist0010),
   (⟨3,0,2,1⟩,hist3021),
   (⟨3,1,2,0⟩,hist3120),
   (⟨3,1,0,2⟩,hist3102),
   (⟨3,2,0,1⟩,hist3201),
   (⟨3,0,1,2⟩,hist3012),
   (⟨3,2,1,0⟩,hist3210),
   (⟨2,0,2,1⟩,hist2021),
   (⟨2,1,2,0⟩,hist2120),
   (⟨2,0,1,2⟩,hist2012),
   (⟨2,1,0,1⟩,hist2101),
   (⟨2,0,3,1⟩,hist2031),
   (⟨2,1,3,0⟩,hist2130),
   (⟨2,0,1,3⟩,hist2013),
   (⟨2,1,0,3⟩,hist2103),
   (⟨2,2,0,1⟩,hist2201),
   (⟨2,2,1,0⟩,hist2210),
   (⟨2,3,0,1⟩,hist2301),
   (⟨2,3,1,0⟩,hist2310),
   (⟨2,0,1,1⟩,hist2011),
   (⟨2,0,0,1⟩,hist2001),
   (⟨2,1,1,0⟩,hist2110),
   (⟨2,1,0,0⟩,hist2100),
   (⟨1,3,0,2⟩,hist1302),
   (⟨1,2,0,2⟩,hist1202),
   (⟨1,0,1,2⟩,hist1012),
   (⟨1,3,2,0⟩,hist1320),
   (⟨1,0,0,1⟩,hist1001),
   (⟨1,0,1,1⟩,hist1011),
   (⟨1,0,3,2⟩,hist1032),
   (⟨1,2,2,0⟩,hist1220),
   (⟨1,0,2,2⟩,hist1022),
   (⟨1,2,0,3⟩,hist1203),
   (⟨1,1,2,0⟩,hist1120),
   (⟨1,1,0,2⟩,hist1102),
   (⟨1,0,2,3⟩,hist1023),
   (⟨1,0,0,2⟩,hist1002),
   (⟨1,1,0,0⟩,hist1100),
   (⟨1,2,0,0⟩,hist1200),
   (⟨0,2,1,2⟩,hist0212),
   (⟨1,1,1,0⟩,hist1110),
   (⟨1,2,3,0⟩,hist1230),
   (⟨1,0,0,0⟩,hist1000),
   (⟨0,3,1,2⟩,hist0312),
   (⟨0,3,2,1⟩,hist0321),
   (⟨0,2,1,3⟩,hist0213),
   (⟨0,2,2,1⟩,hist0221),
   (⟨0,2,3,1⟩,hist0231),
   (⟨0,2,1,1⟩,hist0211),
   (⟨0,1,1,2⟩,hist0112),
   (⟨0,1,3,2⟩,hist0132),
   (⟨0,0,2,1⟩,hist0021),
   (⟨0,1,2,2⟩,hist0122),
   (⟨0,0,1,1⟩,hist0011),
   (⟨0,0,1,2⟩,hist0012),
   (⟨0,1,1,1⟩,hist0111),
   (⟨0,0,0,1⟩,hist0001),
   (⟨0,0,0,0⟩,hist0000),
   (⟨0,1,2,3⟩,hist0123)]

def ledger := entries.map Prod.snd

inductive Certified : List (Quad × List Nat) → Prop where
  | nil : Certified []
  | cons {p : Quad} {l : List Nat} {rest : List (Quad × List Nat)} :
    Correct p l → Certified rest → Certified ((p,l)::rest)

theorem Certified.get {a} (e : Certified a) : ∀ b ∈ a, Correct b.1 b.2 := by
  induction e with
  | nil => simp
  | cons h _ ih =>
    intro b m
    rcases mem_cons.mp m with rfl|t
    · exact h
    · exact ih b t

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem certified : Certified entries := by
  unfold entries
  refine .cons h0010 ?_
  refine .cons h3021 ?_
  refine .cons h3120 ?_
  refine .cons h3102 ?_
  refine .cons h3201 ?_
  refine .cons h3012 ?_
  refine .cons h3210 ?_
  refine .cons h2021 ?_
  refine .cons h2120 ?_
  refine .cons h2012 ?_
  refine .cons h2101 ?_
  refine .cons h2031 ?_
  refine .cons h2130 ?_
  refine .cons h2013 ?_
  refine .cons h2103 ?_
  refine .cons h2201 ?_
  refine .cons h2210 ?_
  refine .cons h2301 ?_
  refine .cons h2310 ?_
  refine .cons h2011 ?_
  refine .cons h2001 ?_
  refine .cons h2110 ?_
  refine .cons h2100 ?_
  refine .cons h1302 ?_
  refine .cons h1202 ?_
  refine .cons h1012 ?_
  refine .cons h1320 ?_
  refine .cons h1001 ?_
  refine .cons h1011 ?_
  refine .cons h1032 ?_
  refine .cons h1220 ?_
  refine .cons h1022 ?_
  refine .cons h1203 ?_
  refine .cons h1120 ?_
  refine .cons h1102 ?_
  refine .cons h1023 ?_
  refine .cons h1002 ?_
  refine .cons h1100 ?_
  refine .cons h1200 ?_
  refine .cons h0212 ?_
  refine .cons h1110 ?_
  refine .cons h1230 ?_
  refine .cons h1000 ?_
  refine .cons h0312 ?_
  refine .cons h0321 ?_
  refine .cons h0213 ?_
  refine .cons h0221 ?_
  refine .cons h0231 ?_
  refine .cons h0211 ?_
  refine .cons h0112 ?_
  refine .cons h0132 ?_
  refine .cons h0021 ?_
  refine .cons h0122 ?_
  refine .cons h0011 ?_
  refine .cons h0012 ?_
  refine .cons h0111 ?_
  refine .cons h0001 ?_
  refine .cons h0000 ?_
  refine .cons h0123 ?_
  exact .nil

theorem sizes : ledger.length = 59 ∧
    (ledger.all (fun l => decide (l.length ≤ 211)) = true) := by decide +kernel

theorem covers : (sRows.all fun row => (entries.map Prod.fst).contains row.rep) = true := by
  decide +kernel

theorem locatePoly (p : Quad) : ∃ l ∈ ledger, Correct p l := by
  obtain ⟨r,h,e⟩ := sRepresented p
  have m : r.rep ∈ entries.map Prod.fst := contains_iff_mem.mp (all_eq_true.mp covers _ h)
  obtain ⟨⟨v,l⟩,hl,eq⟩ := mem_map.mp m
  change v = r.rep at eq
  subst v
  exact ⟨l,mem_map.mpr ⟨_,hl,rfl⟩,fun k => (e 10 k).trans (certified.get _ hl k)⟩

theorem size_of_mem {l : List Nat} (m : l ∈ ledger) : l.length ≤ 211 :=
  of_decide_eq_true (all_eq_true.mp sizes.2 _ m)

theorem no_larger (p : Quad) (k : Nat) (b : 210 < k) : p.N 10 k = 0 := by
  obtain ⟨l,m,c⟩ := locatePoly p
  have n := size_of_mem m
  exact (c k).trans (coeff_zero (by omega))

theorem coeff_difference (k : Nat) :
    (⟨3,0,1,2⟩ : Quad).N 10 k + 2 * hit 3 k =
      (⟨3,2,0,1⟩ : Quad).N 10 k + hit 2 k + hit 4 k := by
  rw [N,N,h3012 k,h3201 k]
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | i+5 =>
    have a : hist3012.length = 5 := rfl
    have b : hist3201.length = 5 := rfl
    rw [coeff_zero (l := hist3012) (by omega),coeff_zero (l := hist3201) (by omega)]
    simp only [hit,Nat.beq_eq,Bool.cond_eq_ite]
    split <;> split <;> split <;> omega

#print axioms locatePoly
#print axioms coeff_difference
end Wilf.Polys

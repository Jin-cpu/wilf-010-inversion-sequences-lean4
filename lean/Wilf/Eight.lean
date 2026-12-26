import Wilf.Patterns
import Wilf.Relabel

/-! Match the eight general proofs to the six-comparison definition. -/
namespace Wilf.Quad

theorem pat1101 : (⟨1,1,0,1⟩ : Quad).pat = p1101 := by
  unfold p1101
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem pat1011 : (⟨1,0,1,1⟩ : Quad).pat = p1011 := by
  unfold p1011
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem eq1101 : (⟨1,1,0,1⟩ : Quad).WilfEq (⟨1,0,1,1⟩ : Quad) := by
  unfold WilfEq
  rw [pat1101,pat1011]
  exact wilf1101

private theorem pat2201 : (⟨2,2,0,1⟩ : Quad).pat = p2201 := by
  unfold p2201
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

private theorem pat2210 : (⟨2,2,1,0⟩ : Quad).pat = p2210 := by
  unfold p2210
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem eq2201 : (⟨2,2,0,1⟩ : Quad).WilfEq (⟨2,2,1,0⟩ : Quad) := by
  unfold WilfEq
  rw [pat2201,pat2210]
  exact wilf2201

private theorem pat2301 : (⟨2,3,0,1⟩ : Quad).pat = p2301 := by
  unfold p2301
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

private theorem pat2310 : (⟨2,3,1,0⟩ : Quad).pat = p2310 := by
  unfold p2310
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem eq2301 : (⟨2,3,0,1⟩ : Quad).WilfEq (⟨2,3,1,0⟩ : Quad) := by
  unfold WilfEq
  rw [pat2301,pat2310]
  exact wilf2301

private theorem pat2021 : (⟨2,0,2,1⟩ : Quad).pat = p2021 := by
  unfold p2021 Gap.pattern
  apply pat_congr
  intro a b c d
  simp [order_iff,Tail.Ord]
  omega

private theorem pat2120 : (⟨2,1,2,0⟩ : Quad).pat = p2120 := by
  unfold p2120 Gap.pattern
  apply pat_congr
  intro a b c d
  simp [order_iff,Tail.Ord]
  omega

theorem eq2021 : (⟨2,0,2,1⟩ : Quad).WilfEq (⟨2,1,2,0⟩ : Quad) := by
  unfold WilfEq
  rw [pat2021,pat2120]
  exact wilf2021

theorem pat2012 : (⟨2,0,1,2⟩ : Quad).pat = p2012 := by
  unfold p2012
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem pat2102 : (⟨2,1,0,2⟩ : Quad).pat = p2102 := by
  unfold p2102
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem eq2012 : (⟨2,0,1,2⟩ : Quad).WilfEq (⟨2,1,0,2⟩ : Quad) := by
  unfold WilfEq
  rw [pat2012,pat2102]
  exact wilf2012

private theorem pat3201 : (⟨3,2,0,1⟩ : Quad).pat = p3201 := by
  unfold p3201
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

private theorem pat3210 : (⟨3,2,1,0⟩ : Quad).pat = p3210 := by
  unfold p3210
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem eq3201 : (⟨3,2,0,1⟩ : Quad).WilfEq (⟨3,2,1,0⟩ : Quad) := by
  unfold WilfEq
  rw [pat3201,pat3210]
  exact wilf3201

private theorem pat0312 : (⟨0,3,1,2⟩ : Quad).pat = p0312 := by
  unfold p0312 Lead
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

private theorem pat0321 : (⟨0,3,2,1⟩ : Quad).pat = p0321 := by
  unfold p0321 Lead
  apply pat_congr
  intro a b c d
  simp [order_iff]
  omega

theorem eq0312 : (⟨0,3,1,2⟩ : Quad).WilfEq (⟨0,3,2,1⟩ : Quad) := by
  unfold WilfEq
  rw [pat0312,pat0321]
  exact wilf0312

private theorem pat0211 : (⟨0,2,1,1⟩ : Quad).pat = p0211 := by
  unfold p0211 Lead
  apply pat_congr
  intro a b c d
  simp [order_iff,Repeat.rel]
  omega

private theorem pat0212 : (⟨0,2,1,2⟩ : Quad).pat = p0212 := by
  unfold p0212 Lead
  apply pat_congr
  intro a b c d
  simp [order_iff,Repeat.rel]
  omega

theorem eq0211 : (⟨0,2,1,1⟩ : Quad).WilfEq (⟨0,2,1,2⟩ : Quad) := by
  unfold WilfEq
  rw [pat0211,pat0212]
  exact wilf0211

#print axioms eq1101
#print axioms eq2201
#print axioms eq2301
#print axioms eq2021
#print axioms eq2012
#print axioms eq3201
#print axioms eq0312
#print axioms eq0211
end Wilf.Quad

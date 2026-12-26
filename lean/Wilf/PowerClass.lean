import Wilf.PowerTest

namespace Wilf.Quad
open List Occ Moments Polys

private theorem sameLedger {f : List Nat → Nat} {a b : List Nat}
    (m : a ∈ ledger) (n : b ∈ ledger)
    (d : (ledger.map f).Nodup) (val : f a = f b) : a = b := by
  obtain ⟨i,hi,rfl⟩ := mem_iff_getElem.mp m
  obtain ⟨j,hj,rfl⟩ := mem_iff_getElem.mp n
  have x : i < (ledger.map f).length := by rw [length_map]; exact hi
  have y : j < (ledger.map f).length := by rw [length_map]; exact hj
  have z : i = j := d.eq_of_getElem_eq x y (by simp only [getElem_map,val])
  subst j
  rfl

private theorem common {p q : Quad} {l : List Nat} (a : Correct p l) (b : Correct q l) :
    p.StrongEq q := (strong_two p q).mpr
  ⟨(a 1).trans (b 1).symm,(a 2).trans (b 2).symm⟩

/-- Every *single* positive integer moment of order at least two
separates the strong classes at length ten. -/
theorem power_criterion (r : Nat) (h : 2 ≤ r) (p q : Quad) :
    p.StrongEq q ↔ p.powerSum r = q.powerSum r := by
  refine ⟨fun e => sum_strong e r,fun v => ?_⟩
  obtain ⟨a,ma,ca⟩ := locatePoly p
  obtain ⟨b,mb,cb⟩ := locatePoly q
  rw [sum_correct ca (size_of_mem ma),sum_correct cb (size_of_mem mb)] at v
  obtain rfl := sameLedger ma mb (separates r h) v
  exact common ca cb

theorem second_criterion (p q : Quad) :
    p.StrongEq q ↔ p.powerSum 2 = q.powerSum 2 := power_criterion 2 (by decide) _ _

theorem pairs_criterion (p q : Quad) :
    p.StrongEq q ↔ p.orderedPairs = q.orderedPairs := by
  refine ⟨fun e => ?_,fun v => ?_⟩
  · rw [orderedPairs,orderedPairs,sum_strong e,sum_strong e]
  · obtain ⟨a,ma,ca⟩ := locatePoly p
    obtain ⟨b,mb,cb⟩ := locatePoly q
    simp only [orderedPairs,sum_correct ca (size_of_mem ma),
      sum_correct cb (size_of_mem mb)] at v
    obtain rfl := sameLedger ma mb pairs_test v
    exact common ca cb

theorem least_power (r : Nat) (h : 1 ≤ r) :
    (∀ p q : Quad, p.StrongEq q ↔ p.powerSum r = q.powerSum r) ↔ 2 ≤ r := by
  refine ⟨fun z => ?_,fun v => power_criterion r v⟩
  by_cases e : r = 1
  · subst r
    exact False.elim (weak_fail ((z _ _).mpr
      (second_difference.1.trans second_difference.2.1.symm)))
  · omega

#print axioms power_criterion
#print axioms pairs_criterion
#print axioms least_power
end Wilf.Quad

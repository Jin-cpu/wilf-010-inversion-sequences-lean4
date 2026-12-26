import Wilf.Quick
import Wilf.Minimum

namespace Wilf.Occ
open List

def overflow (cap i : Nat) : Nat := if i < cap then 0 else 1

theorem no_big {p : Quad} {n cap : Nat} (z : reward p (overflow cap) [] 1 n = 0) (k : Nat) (l : cap ≤ k) :
    dist p.pat n k = 0 := by
  classical
  apply length_eq_zero_iff.mpr
  apply filter_eq_nil_iff.mpr
  intro w m e
  obtain ⟨c,a⟩ := of_decide_eq_true e
  have t : ∀ (xs : List Word) (f : Word → Nat), (xs.map f).sum = 0 → w ∈ xs → f w = 0 := by
    intro xs f
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [map_cons,sum_cons,Nat.add_eq_zero_iff,mem_cons]
      rintro ⟨r,s⟩ (rfl|y)
      · exact r
      · exact ih s y
  have x := t (allWords 1 n)
    (fun v => if Clean ([] ++ v) then overflow cap (occ p.pat ([] ++ v)) else 0) z m
  simp [c,a,overflow,Nat.not_lt.mpr l] at x

/-- Counts of multiplicities 1 and 2 and the number with more than 2. -/
def smallProfile (p : Quad) (n : Nat) :=
  (tally p (hit 1) n,tally p (hit 2) n,tally p (overflow 3) n)

def firstTen (p : Quad) := (range 10).map (smallProfile p)

def smallData : List (Nat × Nat × Nat) :=
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
   (0,0,0),(0,0,0),(0,0,0),(1,0,0),(29,5,0)]

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem earlyLeft : firstTen ⟨3,0,1,2⟩ = smallData := by decide +kernel
theorem earlyRight : firstTen ⟨3,2,0,1⟩ = smallData := by decide +kernel

theorem early (n : Nat) (h : n < 10) (k : Nat) :
    dist (⟨3,0,1,2⟩ : Quad).pat n k = dist (⟨3,2,0,1⟩ : Quad).pat n k := by
  have m : n ∈ range 10 := mem_range.mpr h
  have t := map_inj_left.mp (earlyLeft.trans earlyRight.symm) n m
  have z : ∀ p : Quad, firstTen p = smallData → reward p (overflow 3) [] 1 n = 0 := by
    intro p e
    have s : smallProfile p n ∈ smallData :=
      e ▸ (show smallProfile p n ∈ firstTen p from mem_map.mpr ⟨n,m,rfl⟩)
    have f : smallData.all (fun i => i.2.2 == 0) = true := by decide +kernel
    rw [← tally_correct p (overflow 3) (by omega)]
    exact eq_of_beq (all_eq_true.mp f _ s)
  simp only [smallProfile,Prod.mk.injEq,tally_hit _ (Nat.le_of_lt h)] at t
  match k with
  | 0 =>
    rw [dist_zero,dist_zero]
    exact Quad.agree11 n (by omega)
  | 1 => exact t.1
  | 2 => exact t.2.1
  | k+3 => rw [no_big (z _ earlyLeft) _ (by omega),no_big (z _ earlyRight) _ (by omega)]

#print axioms early
end Wilf.Occ

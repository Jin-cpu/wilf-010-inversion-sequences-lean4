import Wilf.Occurrences

namespace Wilf.Occ
open List
variable {p q : Property} {n k : Nat} {w v : Word}

open scoped Classical in
noncomputable def bucket (p : Property) (n k : Nat) :=
  (allWords 1 n).filter (fun w => decide (Clean w ∧ occ p w = k))

noncomputable def dist (p : Property) (n k : Nat) := (bucket p n k).length

def Strong (p q : Property) := ∀ n k, dist p n k = dist q n k

theorem Strong.refl (p : Property) : Strong p p := fun _ _ => rfl
theorem Strong.symm (e : Strong p q) : Strong q p := fun n k => (e n k).symm
theorem Strong.trans {r : Property} (h : Strong p q) (g : Strong q r) : Strong p r :=
  fun n k => (h n k).trans (g n k)

theorem mem_bucket : w ∈ bucket p n k ↔
    w.length = n ∧ Bounded 1 w ∧ Clean w ∧ occ p w = k := by
  simp [bucket,allWords_iff,and_assoc]

theorem bucket_nd (p : Property) (n k : Nat) : (bucket p n k).Nodup :=
  (Census.allWords_nodup 1 n).sublist filter_sublist

theorem dist_zero (p : Property) (n : Nat) : dist p n 0 = count n p := by
  have h : ∀ w, w ∈ bucket p n 0 ↔ w ∈ members n p :=
    fun w => by rw [mem_bucket,mem_members,occ_zero,Class]
  exact Nat.le_antisymm
    ((bucket_nd p n 0).length_le_of_subset (fun {_} m => (h _).mp m))
    ((members_nodup n _).length_le_of_subset (fun {_} m => (h _).mpr m))

theorem Strong.wilf (h : Strong p q) : Equivalent p q := by
  intro n
  rw [← dist_zero,← dist_zero]
  exact h n 0

theorem of_redundant (hp : ∀ u, Clean u → Avoid p u) (hq : ∀ u, Clean u → Avoid q u) :
    Strong p q := by
  intro n k
  have t : ∀ w, w ∈ bucket p n k ↔ w ∈ bucket q n k := by
    intro w
    rw [mem_bucket,mem_bucket]
    by_cases h : Clean w
    · rw [occ_zero.mpr (hp w h),occ_zero.mpr (hq w h)]
    · simp [h]
  exact Nat.le_antisymm
    ((bucket_nd p n k).length_le_of_subset (fun {_} m => (t _).mp m))
    ((bucket_nd q n k).length_le_of_subset (fun {_} m => (t _).mpr m))

private theorem carry (f : Flip w v) (h : Clean w) (l : LocalEnds p) (r : LocalEnds q)
    (z : ¬ p []) (t : ¬ q []) (e : ∀ u, p u ↔ q u.reverse) : occ p w = occ q v := by
  induction f with
  | nil => exact (occ_reverse e []).symm
  | @next x a b c bl g ih =>
    have s := (block_facts bl h).2
    have m : Apart a.reverse c := fun i y w => s i (mem_reverse.mp y) ((g.mem _).mpr w)
    rw [occ_append l z s,occ_append r t m,occ_reverse e,ih ((clean_append s).mp h).2]

private theorem transport (l : LocalEnds p) (r : LocalEnds q)
    (z : ¬ p []) (t : ¬ q []) (e : ∀ u, p u ↔ q u.reverse) (n k : Nat) :
    dist p n k ≤ dist q n k := by
  classical
  have total : ∀ w ∈ bucket p n k, ∃ v ∈ bucket q n k, Flip w v := by
    intro w m
    obtain ⟨size,b,c,h⟩ := mem_bucket.mp m
    have h0 : LocalEnds (fun _ => False) := fun _ _ _ _ h => h.elim
    obtain ⟨v,g,u,bv,cv,_⟩ := flip_exists h0 h0 (by simp) 1 w b c (fun _ _ => id)
    exact ⟨v,mem_bucket.mpr ⟨u.trans size,bv,cv,(carry g c l r z t e).symm.trans h⟩,g⟩
  let f := fun w => if m : w ∈ bucket p n k then Classical.choose (total w m) else []
  have spec : ∀ w ∈ bucket p n k, f w ∈ bucket q n k ∧ Flip w (f w) := by
    intro w m
    simp only [f,dite_eq_left m]
    exact Classical.choose_spec (total w m)
  have nd : ((bucket p n k).map f).Nodup := by
    apply pairwise_map.mpr
    apply (bucket_nd _ _ _).imp_of_mem
    intro a b ma mb ne eq
    have u := (spec a ma).2
    rw [eq] at u
    exact ne (u.symm.unique _ (spec b mb).2.symm)
  have sub : (bucket p n k).map f ⊆ bucket q n k := by
    intro y m
    obtain ⟨i,a,rfl⟩ := mem_map.mp m
    exact (spec i a).1
  simpa only [length_map,dist] using nd.length_le_of_subset sub

/-- All multiplicities, for any family of patterns with identical endpoints. -/
theorem reflect (p : Property) (closed : ∀ v, p v → ClosedWord v) :
    Strong p (fun w => p w.reverse) := by
  have l := local_of_closed closed
  have r : LocalEnds (fun w => p w.reverse) := by
    apply local_of_closed
    intro w m
    obtain ⟨x,a,b,e,d⟩ := closed w.reverse m
    exact ⟨x,b.reverse,a.reverse,by simpa using congrArg List.reverse d,
      by simpa using congrArg List.reverse e⟩
  have z : ¬ p [] := by
    intro h
    obtain ⟨_,_,_,e,_⟩ := closed _ h
    contradiction
  exact fun n k => Nat.le_antisymm (transport l r z z (by simp) n k)
    (transport r l z z (fun _ => Iff.rfl) n k)

end Wilf.Occ

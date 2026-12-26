import Wilf.Split

/-! Small finite alphabets in pure Lean. No reliance on the order of insertion
of a key, and no assumptions about the ambient alphabet. -/
namespace Wilf.Gap
open List Tail
variable {u v a b t : Word} {x y i j : Nat} {f : Nat → Nat}

private def uniq : Word → Word
  | [] => []
  | x::u => if x ∈ u then uniq u else x :: uniq u

private theorem uniq_spec (w : Word) : (uniq w).Nodup ∧ Same (uniq w) w := by
  induction w with
  | nil => exact ⟨by simp [uniq],fun _ => Iff.rfl⟩
  | cons x u ih =>
    rw [uniq]
    split
    · rename_i h
      refine ⟨ih.1,fun z => ?_⟩
      rw [ih.2,mem_cons]
      exact ⟨.inr,fun k => k.elim (fun e => e.symm ▸ h) id⟩
    · rename_i h
      exact ⟨nodup_cons.mpr ⟨fun m => h ((ih.2 _).mp m),ih.1⟩,
        fun z => by simp only [mem_cons,ih.2 z]⟩

def keys (w : Word) : Word := (uniq w).mergeSort (fun i j => decide (i ≤ j))
def card (w : Word) := (keys w).length

@[simp] theorem mem_keys : x ∈ keys u ↔ x ∈ u :=
  mem_mergeSort.trans ((uniq_spec _).2 x)

theorem nd_keys (u : Word) : (keys u).Nodup :=
  (mergeSort_perm _ _).nodup_iff.mpr (uniq_spec u).1

theorem sorted (u : Word) : (keys u).Pairwise (· < ·) := by
  have h : (keys u).Pairwise (fun i j => decide (i ≤ j) = true) :=
    pairwise_mergeSort (le := fun i j => decide (i ≤ j))
      (by simp; intros; omega) (by simp; intros; omega) _
  exact (h.and (nd_keys u)).imp (by simp; intros; omega)

theorem card_of (n : t.Nodup) (m : Same t u) : t.length = card u := by
  apply Nat.le_antisymm
  · exact n.length_le_of_subset (fun {_} h => mem_keys.mpr ((m _).mp h))
  · exact (nd_keys u).length_le_of_subset (fun {_} h => (m _).mpr (mem_keys.mp h))

theorem card_same (m : Same u v) : card u = card v :=
  card_of (nd_keys u) (fun _ => mem_keys.trans (m _))

theorem card_strict (s : u ⊆ v) (m : x ∈ v) (n : x ∉ u) : card u < card v := by
  have nd := nodup_cons.mpr ⟨fun h => n (mem_keys.mp h),nd_keys u⟩
  have sub : x :: keys u ⊆ keys v := by
    intro i hi
    rcases mem_cons.mp hi with rfl|k
    · exact mem_keys.mpr m
    · exact mem_keys.mpr (s (mem_keys.mp k))
  exact nd.length_le_of_subset sub

theorem card_full (s : u ⊆ v) (h : card u = card v) : Same u v := by
  intro z
  refine ⟨fun m => s m,fun k => Classical.byContradiction (fun n => ?_)⟩
  have := card_strict s k n
  omega

theorem card_join (s : Apart a b) : card (a ++ b) = card a + card b := by
  have nd : (keys a ++ keys b).Nodup := nodup_append.mpr
    ⟨nd_keys a,nd_keys b,fun i m j k e => s i (mem_keys.mp m) (e.symm ▸ mem_keys.mp k)⟩
  have t := card_of (u := a ++ b) nd (fun _ => by simp)
  simpa only [length_append,card] using t.symm

def Inc (f : Nat → Nat) (u : Word) := ∀ i ∈ u, ∀ j ∈ u, i < j → f i < f j

theorem Inc.inj (h : Inc f u) (m : i ∈ u) (k : j ∈ u) (e : f i = f j) : i = j := by
  have p := h i m j k
  have q := h j k i m
  omega

theorem Inc.iff (h : Inc f u) (m : i ∈ u) (k : j ∈ u) : f i < f j ↔ i < j := by
  refine ⟨fun l => ?_,h _ m _ k⟩
  have p := h _ k _ m
  by_cases e : i = j
  · subst j; omega
  · omega

theorem Inc.restrict (h : Inc f u) (s : v ⊆ u) : Inc f v := fun i m j k => h i (s m) j (s k)

theorem Inc.card_map (h : Inc f u) : card (u.map f) = card u := by
  have nd : ((keys u).map f).Nodup := by
    apply pairwise_map.mpr
    exact (nd_keys u).imp_of_mem (fun a b ne e => ne (h.inj (mem_keys.mp a) (mem_keys.mp b) e))
  have eq := card_of (u := u.map f) nd (fun _ => by simp)
  simpa [card] using eq.symm

def low (x : Nat) (u : Word) := u.filter (fun z => decide (z < x))
def rank (x : Nat) (u : Word) := card (low x u)

@[simp] theorem mem_low : i ∈ low x u ↔ i ∈ u ∧ i < x := by simp [low]

theorem rank_head (x : Nat) (u : Word) : rank x (x::u) = rank x u := by
  simp [rank, low]

theorem Inc.rank_map (h : Inc f u) (m : x ∈ u) : rank (f x) (u.map f) = rank x u := by
  have eq : low (f x) (u.map f) = (low x u).map f := by
    rw [low,filter_map,low]
    congr 1
    apply filter_congr
    intro i k
    simp [h.iff k m]
  rw [rank,eq,rank]
  exact (h.restrict (v := low x u) (fun {_} k => (mem_low.mp k).1)).card_map

theorem rank_det (m : Same u v) (a : x ∈ u) (b : y ∈ v)
    (e : rank x u = rank y v) : x = y := by
  have inc {w z : Word} {l r : Nat} (h : Same w z) (p : l ∈ w) (lt : l < r) :
      rank l w < rank r z := by
    apply card_strict (x := l)
    · intro i t
      obtain ⟨t,k⟩ := mem_low.mp t
      exact mem_low.mpr ⟨(h _).mp t,by omega⟩
    · exact mem_low.mpr ⟨(h _).mp p,lt⟩
    · simp
  have l := inc (r := y) m a
  have r := inc (r := x) (fun z => (m z).symm) b
  omega

private theorem ordered_index (s : t.Pairwise (· < ·)) (a : x ∈ t) (b : y ∈ t)
    (lt : x < y) : t.idxOf x < t.idxOf y := by
  have i := idxOf_lt_length_iff.mpr a
  have j := idxOf_lt_length_iff.mpr b
  have p := pairwise_iff_getElem.mp s _ _ j i
  rw [getElem_idxOf j, getElem_idxOf i] at p
  have ne : t.idxOf x ≠ t.idxOf y := by
    intro e
    have z := congrArg (fun k => t[k]?) e
    simp only [getElem?_eq_getElem i,getElem?_eq_getElem j,getElem_idxOf,Option.some.injEq] at z
    omega
  omega

/-- Match the k-th smallest distinct letter to the k-th target. -/
theorem rename_into (u : Word) (s : t.Pairwise (· < ·)) (sz : card u = t.length) :
    ∃ f, Inc f u ∧ Same (u.map f) t := by
  let f := fun i => t[(keys u).idxOf i]?.getD 0
  have idx : ∀ i ∈ u, (keys u).idxOf i < t.length := by
    intro i m
    rw [← sz]
    exact idxOf_lt_length_iff.mpr (mem_keys.mpr m)
  have val : ∀ i, ∀ h : (keys u).idxOf i < t.length, f i = t[(keys u).idxOf i] := by
    intro i h
    simp [f, getElem?_eq_getElem h]
  have inc : Inc f u := by
    intro i a j b l
    rw [val _ (idx _ a),val _ (idx _ b)]
    exact pairwise_iff_getElem.mp s _ _ _ _
      (ordered_index (sorted u) (mem_keys.mpr a) (mem_keys.mpr b) l)
  refine ⟨f,inc,card_full ?_ ?_⟩
  · intro i m
    obtain ⟨z,h,rfl⟩ := mem_map.mp m
    rw [val _ (idx _ h)]
    exact getElem_mem _
  · rw [inc.card_map,sz]
    exact card_of (s.imp (fun l => Nat.ne_of_lt l)) (fun _ => Iff.rfl)

end Wilf.Gap

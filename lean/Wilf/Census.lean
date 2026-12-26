import Wilf.Repeat

/-! Cardinality recursion, before any bit operations are introduced. -/
namespace Wilf.Census
open List

abbrev Rule := Nat → Nat → Nat → Nat → Prop
variable {P : Rule} {w v : Word} {k n x : Nat}

private theorem flat_words (xs : Word) (h : xs.Nodup) (l : List Word) (t : l.Nodup) :
    (xs.flatMap fun x => l.map (x::·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨p,q⟩ := nodup_cons.mp h
    rw [flatMap_cons,nodup_append]
    refine ⟨pairwise_map.mpr (t.imp (fun e f => e (cons.inj f).2)),ih q,?_⟩
    intro a m b j eq
    obtain ⟨s,_,rfl⟩ := mem_map.mp m
    obtain ⟨y,my,i⟩ := mem_flatMap.mp j
    obtain ⟨r,_,rfl⟩ := mem_map.mp i
    exact p ((cons.inj eq).1.symm ▸ my)

theorem allWords_nodup (k n : Nat) : (allWords k n).Nodup := by
  induction n generalizing k with
  | zero => simp [allWords]
  | succ n ih => exact flat_words _ nodup_range _ (ih _)

def OK (P : Rule) (w : Word) := Clean w ∧ Avoid (Four P) w

theorem OK.sub (h : OK P w) (s : v <+ w) : OK P v :=
  ⟨h.1.sub s,fun _ t => h.2 _ (t.trans s)⟩

theorem ok_nil (P : Rule) : OK P [] := by
  exact ⟨fun _ _ _ s => by simp at s,avoid_four.mpr (fun _ _ _ _ _ s => by simp at s)⟩

open scoped Classical in
noncomputable def pool (P : Rule) (w : Word) (k n : Nat) :=
  (allWords k n).filter (fun u => decide (OK P (w ++ u)))

noncomputable def ways (P : Rule) (w : Word) (k n : Nat) := (pool P w k n).length

theorem mem_pool : v ∈ pool P w k n ↔ v.length = n ∧ Bounded k v ∧ OK P (w ++ v) := by
  simp [pool,allWords_iff,and_assoc]

theorem count_eq (P : Rule) (n : Nat) : count n (Four P) = ways P [] 1 n := by
  have m : ∀ v, v ∈ members n (Four P) ↔ v ∈ pool P [] 1 n := by
    intro v
    simp [mem_members,mem_pool,Class,OK]
  exact Nat.le_antisymm
    ((members_nodup n _).length_le_of_subset (fun {_} h => (m _).mp h))
    (((allWords_nodup 1 n).sublist filter_sublist).length_le_of_subset
      (fun {_} h => (m _).mpr h))

theorem reject (bad : ¬ OK P w) (k n : Nat) : ways P w k n = 0 := by
  apply length_eq_zero_iff.mpr
  cases e : pool P w k n with
  | nil => rfl
  | cons a u =>
    have m : a ∈ pool P w k n := by simp [e]
    exact (bad ((mem_pool.mp m).2.2.sub (sublist_append_left w a))).elim

theorem accept (h : OK P w) (k : Nat) : ways P w k 0 = 1 := by
  simp [ways,pool,allWords,h]

/-- Primitive bounded sum, with the summands fed literal indices by Nat.rec. -/
def addUp (n : Nat) (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i r => Nat.add r (f i)) n

theorem addUp_succ (n : Nat) (f : Nat → Nat) : addUp (n+1) f = addUp n f + f n := rfl

theorem addUp_congr {f g : Nat → Nat} (h : ∀ i < k, f i = g i) :
    addUp k f = addUp k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [addUp_succ,addUp_succ,h k (by omega),ih (fun i l => h i (by omega))]

private theorem addUp_length (k : Nat) (g : Nat → List Word) :
    ((range k).flatMap g).length = addUp k (fun i => (g i).length) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [range_succ,flatMap_append,ih,addUp_succ]

theorem ways_succ (P : Rule) (w : Word) (k n : Nat) :
    ways P w k (n+1) = addUp k (fun x => ways P (w ++ [x]) (k+1) n) := by
  unfold ways pool
  rw [allWords,filter_flatMap,addUp_length]
  apply addUp_congr
  intro i _
  rw [filter_map,length_map]
  apply congrArg List.length
  apply filter_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,append_assoc,singleton_append]

end Wilf.Census

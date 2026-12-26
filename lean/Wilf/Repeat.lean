import Wilf.Lead

namespace Wilf
open List

variable {a b c x y : Nat} {u v w : Word}

/-- Remove or use the final position of a sublist witness. -/
theorem snoc_sublist : (u ++ [x] <+ w ++ [y]) ↔ (u ++ [x] <+ w) ∨ (x = y ∧ u <+ w) := by
  constructor
  · intro s
    have t := s.reverse
    simp only [reverse_append, reverse_singleton, singleton_append] at t
    rcases sublist_cons_iff.mp t with h|⟨r,e,f⟩
    · left
      simpa using h.reverse
    · obtain ⟨p,rfl⟩ := cons.inj e
      exact .inr ⟨p,by simpa using f.reverse⟩
  · rintro (s|⟨rfl,s⟩)
    · exact sublist_append_of_sublist_left s
    · exact s.append (.refl _)

theorem snoc_cases (w : Word) : w = [] ∨ ∃ u x, w = u ++ [x] := by
  have eq := reverse_reverse w
  cases e : w.reverse with
  | nil => exact .inl (by simpa [e] using eq.symm)
  | cons x t => exact .inr ⟨t.reverse,x,by simpa [e] using eq.symm⟩

theorem snoc_induct {P : Word → Prop} (w : Word) (nil : P [])
    (snoc : ∀ u x, P u → P (u ++ [x])) : P w := by
  suffices h : ∀ v : Word, P v.reverse by simpa using h w.reverse
  intro v
  induction v with
  | nil => exact nil
  | cons x v ih => simpa only [reverse_cons] using snoc v.reverse x ih

theorem bounded_snoc : Bounded 1 (u ++ [x]) ↔ Bounded 1 u ∧ x < 1 + u.length := by
  simp [bounded_append,Bounded]

theorem Bounded.lt {k : Nat} (h : Bounded k u) (m : x ∈ u) : x < k + u.length := by
  induction u generalizing k with
  | nil => simp at m
  | cons i u ih =>
    obtain ⟨f,g⟩ := h
    rw [length_cons]
    rcases mem_cons.mp m with rfl|m
    · omega
    · have := ih g m
      omega

namespace Repeat
variable {d e : Bool}

/-- true forbids 100, false forbids 101. -/
def rel (d : Bool) : Triple := fun i j k => j < i ∧ k = if d then j else i
def Good (d : Bool) (w : Word) := Clean w ∧ Avoid (Three (rel d)) w

/-- The next old letter is forced. -/
def Pick (d : Bool) (u : Word) (x : Nat) : Prop :=
  if d then (∀ y ∈ u, y ≤ x) else ∃ t, u = t ++ [x]

theorem pick_uniq (h : Pick d u x) (k : Pick d u y) (m : x ∈ u) (n : y ∈ u) : x = y := by
  cases d <;> simp only [Pick,Bool.false_eq_true,ite_false,ite_true] at h k
  · obtain ⟨s,e⟩ := h
    obtain ⟨t,f⟩ := k
    exact (append_singleton_inj.mp (e.symm.trans f)).2
  · exact Nat.le_antisymm (k _ m) (h _ n)

theorem pick_exists (d : Bool) (h : u ≠ []) : ∃ y ∈ u, Pick d u y := by
  cases d
  · obtain ⟨t,y,rfl⟩ := (snoc_cases u).resolve_left h
    exact ⟨y,by simp,⟨t,rfl⟩⟩
  · cases e : u.max? with
    | none => exact (h (max?_eq_none_iff.mp e)).elim
    | some y => exact ⟨y,(max?_eq_some_iff.mp e).1,(max?_eq_some_iff.mp e).2⟩

private theorem pair_order (mx : x ∈ u) (my : y ∈ u) (ne : x ≠ y) :
    [x,y] <+ u ∨ [y,x] <+ u := by
  obtain ⟨s,t,rfl⟩ := mem_iff_append.mp mx
  rcases mem_append.mp my with m|m
  · exact .inr ((singleton_sublist.mpr m).append ((nil_sublist t).cons_cons x))
  · exact .inl (sublist_append_of_sublist_right ((singleton_sublist.mpr
      ((mem_cons.mp m).resolve_left (Ne.symm ne))).cons_cons x))

private theorem forced (g : Good d (u ++ [x])) (mx : x ∈ u) : Pick d u x := by
  have no : ∀ y, x < y → ¬ [x,y] <+ u :=
    fun y e s => g.1 x y e (s.append (.refl [x]))
  have p := avoid_three.mp g.2
  cases d
  · obtain ⟨t,y,rfl⟩ := (snoc_cases u).resolve_left (by intro h; simp [h] at mx)
    by_cases ex : x = y
    · exact ⟨t,by rw [ex]⟩
    have m := (mem_append.mp mx).resolve_right (by simp [ex])
    have f : [x,y] <+ t ++ [y] := (singleton_sublist.mpr m).append (.refl _)
    have l : y < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt (fun h => no y h f)) (Ne.symm ex)
    exact (p x y x ⟨l,rfl⟩ (f.append (.refl [x]))).elim
  · change ∀ y ∈ u, y ≤ x
    intro y my
    apply Nat.le_of_not_lt
    intro l
    have s := (pair_order mx my (Nat.ne_of_lt l)).resolve_left (no y l)
    exact p y x x ⟨l,rfl⟩ (s.append (.refl [x]))

private theorem allowed (g : Good d u) (p : x ∈ u → Pick d u x) : Good d (u ++ [x]) := by
  have no : ∀ i j, i ≠ j → [i,j] <+ u → x = i → (i < j ∨ d = false) → False := by
    intro i j ne s eq low
    subst i
    have h := p (s.subset (by simp))
    cases d
    · obtain ⟨t,rfl⟩ := h
      have s' := (snoc_sublist (u := [x]) (x := j)).mp s
      have v := s'.resolve_right (fun f => ne f.1.symm)
      by_cases l : x < j
      · exact g.1 x j l (v.append (.refl [x]))
      · exact avoid_three.mp g.2 x j x ⟨by omega,rfl⟩ (v.append (.refl [x]))
    · have le := h j (s.subset (by simp))
      exact Nat.not_lt.mpr le (low.resolve_right (by decide))
  constructor
  · intro i j l s
    rcases (snoc_sublist (u := [i,j]) (x := i)).mp s with t|⟨eq,t⟩
    · exact g.1 _ _ l t
    · exact no i j (Nat.ne_of_lt l) t eq.symm (.inl l)
  · apply avoid_three.mpr
    rintro i j k ⟨l,rfl⟩ s
    rcases (snoc_sublist (u := [i,j])).mp s with t|⟨eq,t⟩
    · exact avoid_three.mp g.2 i j _ ⟨l,rfl⟩ t
    · cases d
      · exact no i j (by omega) t eq.symm (.inr rfl)
      · have e : j = x := eq
        subst j
        have le : i ≤ x := p (t.subset (by simp)) i (t.subset (by simp))
        omega

theorem good_snoc : Good d (u ++ [x]) ↔ Good d u ∧ (x ∈ u → Pick d u x) := by
  have sub : u <+ u ++ [x] := sublist_append_left _ _
  exact ⟨fun g => ⟨⟨g.1.sub sub,fun a t => g.2 a (t.trans sub)⟩,forced g⟩,
    fun ⟨g,p⟩ => allowed g p⟩

/-- Store only first occurrences. The list is read from the right. -/
def logRev : Word → List (Option Nat)
  | [] => []
  | x :: u => (if x ∈ u then none else some x) :: logRev u

def log (u : Word) := logRev u.reverse

theorem log_snoc : log (u ++ [x]) = (if x ∈ u then none else some x) :: log u := by
  simp [log,logRev]

theorem det (d : Bool) (u : Word) : ∀ v, Good d u → Good d v → log u = log v → u = v := by
  induction u using snoc_induct with
  | nil =>
    intro v _ _ k
    rcases snoc_cases v with rfl|⟨t,x,rfl⟩
    · rfl
    · rw [log_snoc] at k; contradiction
  | snoc u x ih =>
    intro v f g k
    rcases snoc_cases v with rfl|⟨v,y,rfl⟩
    · rw [log_snoc] at k; contradiction
    rw [log_snoc,log_snoc] at k
    obtain ⟨a,t⟩ := cons.inj k
    obtain ⟨fu,px⟩ := good_snoc.mp f
    obtain ⟨gv,py⟩ := good_snoc.mp g
    obtain rfl := ih _ fu gv t
    apply congrArg (fun z => u ++ [z])
    split at a <;> split at a
    · exact pick_uniq (px ‹_›) (py ‹_›) ‹_› ‹_›
    · contradiction
    · contradiction
    · exact Option.some.inj a

theorem make (d : Bool) (u : Word) (b : Bounded 1 u) :
    ∃ v : Word, v.length = u.length ∧ Bounded 1 v ∧ Good d v ∧ log u = log v ∧ Tail.Same u v := by
  induction u using snoc_induct with
  | nil =>
    exact ⟨[],rfl,b,⟨fun _ _ _ t => by simp at t,avoid_three.mpr
      (fun _ _ _ _ t => by simp at t)⟩,rfl,fun _ => Iff.rfl⟩
  | snoc u x ih =>
    obtain ⟨b,hx⟩ := bounded_snoc.mp b
    obtain ⟨v,l,bv,gv,t,m⟩ := ih b
    by_cases mx : x ∈ u
    · have mv := (m x).mp mx
      obtain ⟨y,my,p⟩ := pick_exists d (u := v) (fun e => by simp [e] at mv)
      refine ⟨v++[y],by simp [l],bounded_snoc.mpr ⟨bv,bv.lt my⟩,
        good_snoc.mpr ⟨gv,fun _ => p⟩,by simp [log_snoc,mx,my,t],?_⟩
      intro i
      simp only [mem_append,mem_singleton,m i]
      exact ⟨fun z => .inl (z.elim id (fun e => e.symm ▸ mv)),
        fun z => .inl (z.elim id (fun e => e.symm ▸ my))⟩
    · have nv : x ∉ v := fun h => mx ((m x).mpr h)
      exact ⟨v++[x],by simp [l],bounded_snoc.mpr ⟨bv,by omega⟩,
        good_snoc.mpr ⟨gv,fun h => (nv h).elim⟩,by simp [log_snoc,mx,nv,t],
        fun z => by simp only [mem_append,m z]⟩

theorem compare (d e : Bool) (n : Nat) :
    count n (Three (rel d)) ≤ count n (Three (rel e)) := by
  apply by_relation n (fun u v => Good d u ∧ log u = log v)
  · rintro u ⟨l,b,c,p⟩
    obtain ⟨v,size,bv,gv,t,_⟩ := make e u b
    exact ⟨v,⟨size.trans l,bv,gv⟩,⟨c,p⟩,t⟩
  · exact fun u w _ a b => det d u w a.1 b.1 (a.2.trans b.2.symm)

end Repeat

def p0211 := Lead (Repeat.rel true)
def p0212 := Lead (Repeat.rel false)

theorem wilf0211 : Equivalent p0211 p0212 := by
  unfold p0211 p0212
  have pos (d : Bool) : ∀ i j k, Repeat.rel d i j k → 0 < i :=
    fun _ _ _ h => Nat.zero_lt_of_lt h.1
  apply (lead _ (pos true)).trans
  refine Equivalent.trans ?_ (lead _ (pos false)).symm
  exact fun n => Nat.le_antisymm (Repeat.compare _ _ n) (Repeat.compare _ _ n)

#print axioms wilf0211
end Wilf

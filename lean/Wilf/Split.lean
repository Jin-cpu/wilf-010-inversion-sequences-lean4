import Wilf.Repeat

/-! A binary version of the gap decomposition. Cut just before the second x.
The part to the right starts with that second x, so empty and final gaps
require no separate list of exceptions. -/
namespace Wilf.Gap
open List
variable {u v a b c : Word} {x i j p : Nat} {d : Bool}

def pattern (d : Bool) := Four fun p i q j =>
  p = q ∧ i < p ∧ j < p ∧ ¬ Tail.Ord d i j

def Good (d : Bool) (w : Word) := Clean w ∧ Avoid (pattern d) w

theorem good_iff : Good d u ↔ Clean u ∧
    ∀ p i j, i < p → j < p → [p,i,p,j] <+ u → Tail.Ord d i j := by
  rw [Good,pattern,avoid_four]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,fun p i j l r s => Classical.byContradiction (fun n => ?_)⟩
    exact g p i p j ⟨rfl,l,r,n⟩ s
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    rintro p i _ j ⟨rfl,l,r,n⟩ s
    exact n (g p i j l r s)

theorem Good.sub (h : Good d u) (s : v <+ u) : Good d v :=
  ⟨h.1.sub s,fun _ f => h.2 _ (f.trans s)⟩

def Below (x : Nat) (a : Word) := ∀ i ∈ a, i < x

theorem Below.out (f : Below x a) : x ∉ a := fun m => Nat.lt_irrefl _ (f _ m)

def Cross (d : Bool) (x : Nat) (a v : Word) :=
  ∀ i ∈ a, ∀ j ∈ v, j < x → Tail.Ord d i j ∧ i ≠ j

theorem Cross.apart (s : Cross d x a v) (h : Below x a) : Apart a v :=
  fun i hi m => (s i hi i m (h _ hi)).2 rfl

theorem Good.fresh (g : Good d u) (m : x ∉ u) : Good d (x::u) := by
  refine good_iff.mpr ⟨Tail.clean_cons.mpr ⟨g.1,fun z _ s => m (s.subset (by simp))⟩,?_⟩
  intro p i j l r s
  rcases sublist_cons_iff.mp s with t|⟨w,e,f⟩
  · exact (good_iff.mp g).2 _ _ _ l r t
  · obtain ⟨rfl,rfl⟩ := cons.inj e
    exact (m (f.subset (by simp))).elim

private theorem cut3 (n : x ∉ a) (s : i::x::u <+ a ++ v) :
    (i::x::u <+ v) ∨ (i ∈ a ∧ x::u <+ v) := by
  obtain ⟨l,r,e,f,g⟩ := sublist_append_iff.mp s
  match l with
  | [] => exact .inl (by simpa [e] using g)
  | [k] =>
    obtain ⟨rfl,rfl⟩ := cons.inj e
    exact .inr ⟨singleton_sublist.mp f,g⟩
  | k::y::l =>
    have eq := (cons.inj (cons.inj e).2).1
    exact (n (f.subset (by simp [eq]))).elim

private theorem cut4 (dis : Apart a v) (s : [p,i,p,j] <+ a ++ v) :
    ([p,i,p,j] <+ v) ∨ ([p,i,p,j] <+ a) ∨ ([p,i,p] <+ a ∧ j ∈ v) := by
  obtain ⟨l,r,e,f,g⟩ := sublist_append_iff.mp s
  match l with
  | [] => exact .inl (by simpa [e] using g)
  | [k] =>
    obtain ⟨rfl,rfl⟩ := cons.inj e
    exact (dis _ (singleton_sublist.mp f) (g.subset (by simp))).elim
  | [k,h] =>
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact (dis p (f.subset (by simp)) (g.subset (by simp))).elim
  | [k,h,t] =>
    simp at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact .inr (.inr ⟨f,singleton_sublist.mp g⟩)
  | k::h::t::z::l =>
    simp at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    exact .inr (.inl f)

theorem join (ga : Good d a) (gv : Good d v) (lo : Below x a) (cross : Cross d x a v) :
    Good d (a ++ v) := by
  have dis := cross.apart lo
  refine good_iff.mpr ⟨(clean_append dis).mpr ⟨ga.1,gv.1⟩,?_⟩
  intro p i j l r s
  rcases cut4 dis s with f|f|⟨t,m⟩
  · exact (good_iff.mp gv).2 _ _ _ l r f
  · exact (good_iff.mp ga).2 _ _ _ l r f
  · exact (cross i (t.subset (by simp)) j m
      (Nat.lt_trans r (lo p (t.subset (by simp))))).1

private theorem skip_ne {r : Word} (n : i ≠ x) (s : i::r <+ x::b) : i::r <+ b :=
  (sublist_cons_iff.mp s).resolve_right (fun ⟨_,e,_⟩ => n (cons.inj e).1)

theorem assemble (ga : Good d a) (gb : Good d (x::b)) (lo : Below x a)
    (cross : Cross d x a (x::b)) : Good d (x::(a ++ x::b)) := by
  have g := join ga gb lo cross
  have guard : Tail.Guard x (a ++ x::b) := by
    intro z l s
    rcases cut3 (u := []) lo.out s with t|⟨m,_⟩
    · exact (Tail.clean_cons.mp gb.1).2 z l (skip_ne (Nat.ne_of_gt l) t)
    · exact Nat.lt_asymm l (lo _ m)
  refine good_iff.mpr ⟨Tail.clean_cons.mpr ⟨g.1,guard⟩,?_⟩
  intro p i j l r s
  rcases sublist_cons_iff.mp s with t|⟨w,e,f⟩
  · exact (good_iff.mp g).2 _ _ _ l r t
  · obtain ⟨rfl,rfl⟩ := cons.inj e
    rcases cut3 lo.out f with t|⟨m,h⟩
    · exact (good_iff.mp gb).2 _ _ _ l r ((skip_ne (Nat.ne_of_lt l) t).cons_cons _)
    · exact (cross _ m _ (h.subset (by simp)) r).1

theorem decompose (g : Good d (x::(a ++ x::b))) (n : x ∉ a) :
    Good d a ∧ Good d (x::b) ∧ Below x a ∧ Cross d x a (x::b) := by
  have lo : Below x a := by
    intro i m
    have ne : i ≠ x := fun e => n (e ▸ m)
    have s := (singleton_sublist.mpr m).append ((nil_sublist b).cons_cons x)
    have l : ¬ x < i := fun h => g.1 _ _ h (s.cons_cons x)
    omega
  refine ⟨g.sub ((sublist_append_left _ _).cons _),
    g.sub ((sublist_append_right _ _).cons _),lo,?_⟩
  intro i m j k lt
  have t := (mem_cons.mp k).resolve_left (Nat.ne_of_lt lt)
  have s := (singleton_sublist.mpr m).append ((singleton_sublist.mpr t).cons_cons x)
  refine ⟨(good_iff.mp g).2 _ _ _ (lo _ m) lt (s.cons_cons x),?_⟩
  intro e
  subst j
  exact g.1 i x (lo _ m) (s.cons x)

theorem first_gap (m : x ∈ u) : ∃ a b, u = a ++ x :: b ∧ x ∉ a := by
  induction u with
  | nil => contradiction
  | cons y u ih =>
    by_cases e : x = y
    · exact ⟨[],u,by simp [e],by simp⟩
    · obtain ⟨a,b,rfl,n⟩ := ih ((mem_cons.mp m).resolve_left e)
      exact ⟨y::a,b,rfl,by simp [e,n]⟩

theorem gap_unique {s t : Word} (h : x ∉ a) (k : x ∉ s)
    (eq : a ++ x::b = s ++ x::t) : a = s ∧ b = t := by
  rcases append_eq_append_iff.mp eq with ⟨r,rfl,e⟩|⟨r,rfl,e⟩
  · cases r with
    | nil => simp_all
    | cons i r =>
      have := (cons.inj e).1
      simp [this] at k
  · cases r with
    | nil => simp_all
    | cons i r =>
      have := (cons.inj e).1
      simp [this] at h

end Wilf.Gap

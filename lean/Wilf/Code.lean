import Wilf.Ranks

/-! A common encoding. It remembers head ranks and the sizes of gap alphabets.
The direction of the inequalities between different gaps is not recorded. -/
namespace Wilf.Gap
open List Tail
variable {x y : Nat} {a b c r s u v w : Word} {d : Bool}

/-- With the direction fixed, a gap gets an extreme slice of a fixed size.
Two putative slices that differ would have an element on each side. -/
theorem slice_unique
    (hu : Cross d x a u) (hv : Cross d x b v) (ha : Below x a) (hb : Below x b)
    (sz : card a = card b) (m : Same (a ++ u) (b ++ v)) :
    Same a b ∧ Same u v := by
  have sub : a ⊆ b := by
    intro i mi
    apply Classical.byContradiction
    intro ni
    have mv := (mem_append.mp ((m i).mp (mem_append.mpr (.inl mi)))).resolve_left ni
    have back : b ⊆ a := by
      intro j mj
      apply Classical.byContradiction
      intro nj
      have mu := (mem_append.mp ((m j).mpr (mem_append.mpr (.inl mj)))).resolve_left nj
      have p := hu i mi j mu (hb _ mj)
      exact p.2 (ord_anti p.1 (hv j mj i mv (ha _ mi)).1)
    exact ni ((card_full back sz.symm i).mpr mi)
  have ab := card_full sub sz
  refine ⟨ab,fun z => ?_⟩
  constructor
  · intro h
    exact (mem_append.mp ((m z).mp (mem_append.mpr (.inr h)))).resolve_left
      (fun k => hu.apart ha _ ((ab z).mpr k) h)
  · intro h
    exact (mem_append.mp ((m z).mpr (mem_append.mpr (.inr h)))).resolve_left
      (fun k => hv.apart hb _ ((ab z).mp k) h)

inductive Code where
  | nil
  | once (r : Nat) (rest : Code)
  | again (r size : Nat) (gap rest : Code)

inductive Enc : Word → Code → Prop where
  | nil : Enc [] .nil
  | once {x : Nat} {u : Word} {p : Code} (absent : x ∉ u) (tail : Enc u p) :
      Enc (x::u) (.once (rank x (x::u)) p)
  | again {x : Nat} {a b : Word} {p q : Code}
      (absent : x ∉ a) (gap : Enc a p) (tail : Enc (x::b) q) :
      Enc (x::(a ++ x::b)) (.again (rank x (x::(a ++ x::b))) (card a) p q)

variable {p q : Code}

theorem Enc.unique (e : Enc u p) : ∀ {v q}, Enc v q → u = v → p = q := by
  induction e with
  | nil =>
    intro v q k h
    cases k <;> simp_all
  | @once x u p n _ ih =>
    intro v q k h
    cases k with
    | nil => contradiction
    | once _ t =>
      obtain ⟨rfl,rfl⟩ := cons.inj h
      rw [ih t rfl]
    | again _ _ _ =>
      obtain ⟨rfl,rfl⟩ := cons.inj h
      simp at n
  | @again x a b p q n _ _ ih ig =>
    intro v r k h
    cases k with
    | nil => contradiction
    | once absent _ =>
      obtain ⟨rfl,rfl⟩ := cons.inj h
      simp at absent
    | again m f g =>
      obtain ⟨rfl,t⟩ := cons.inj h
      obtain ⟨rfl,rfl⟩ := gap_unique n m t
      rw [ih f rfl,ig g rfl]

theorem Enc.recover (e : Enc u p) (g : Good d u) :
    ∀ {v q}, Enc v q → Good d v → Same u v → p = q → u = v := by
  induction e with
  | nil =>
    intro v q k _ _ eq
    cases k <;> cases eq
    rfl
  | @once x u p n _ ih =>
    intro v q k gv m eq
    cases k with
    | nil => contradiction
    | again => contradiction
    | @once y w r l t =>
      obtain ⟨rankeq,rfl⟩ := Code.once.inj eq
      obtain rfl := rank_det m (by simp : x ∈ x::u) (by simp : y ∈ y::w) rankeq
      have tail : Same u w := by
        intro i
        by_cases e : i = x
        · simp [e,n,l]
        · simpa [e] using m i
      exact congrArg (x::·) (ih (g.sub ((Sublist.refl _).cons _)) t
        (gv.sub ((Sublist.refl _).cons _)) tail rfl)
  | @again x a b p q n _ _ ih ig =>
    intro v r k gv m eq
    cases k with
    | nil => contradiction
    | once => contradiction
    | @again y c s t z l f h =>
      obtain ⟨rankeq,sz,rfl,rfl⟩ := Code.again.inj eq
      have xy : x = y := rank_det m (by simp) (by simp) rankeq
      subst y
      obtain ⟨ga,gb,ha,hu⟩ := decompose g n
      obtain ⟨gc,gs,hc,hv⟩ := decompose gv l
      have m' : Same (a ++ x::b) (c ++ x::s) := by
        intro i
        by_cases e : i = x
        · simp [e]
        · simpa [e] using m i
      obtain ⟨ac,bs⟩ := slice_unique hu hv ha hc sz m'
      rw [ih ga f gc ac rfl,ig gb h gs bs rfl]

end Wilf.Gap

import Wilf.Census

/-! A bad subsequence can use the appended position only as its last letter.
The same rule computes every nonempty unfinished suffix of 010 and P. -/
namespace Wilf.Census
open List
variable {P : Rule} {w : Word} {x y z i : Nat}

def one (P : Rule) (w : Word) (i : Nat) :=
  (∃ a, [i,a] <+ w ∧ i < a) ∨ (∃ a b c, [a,b,c] <+ w ∧ P a b c i)
def two (P : Rule) (w : Word) (i j : Nat) :=
  (j ∈ w ∧ j < i) ∨ (∃ a b, [a,b] <+ w ∧ P a b i j)
def three (P : Rule) (w : Word) (i j k : Nat) :=
  (i = k ∧ i < j) ∨ (∃ a ∈ w, P a i j k)

theorem ok_snoc : OK P (w ++ [x]) ↔ OK P w ∧ ¬ one P w x := by
  constructor
  · intro h
    refine ⟨h.sub (sublist_append_left _ _),?_⟩
    rintro (⟨a,t,l⟩|⟨a,b,c,t,l⟩)
    · exact h.1 _ _ l (t.append (.refl [x]))
    · exact avoid_four.mp h.2 _ _ _ _ l (t.append (.refl [x]))
  · rintro ⟨g,h⟩
    constructor
    · intro i j l s
      rcases (snoc_sublist (u := [i,j]) (x := i)).mp s with t|⟨rfl,t⟩
      · exact g.1 i j l t
      · exact h (.inl ⟨j,t,l⟩)
    · apply avoid_four.mpr
      intro i j k l p s
      rcases (snoc_sublist (u := [i,j,k]) (x := l)).mp s with t|⟨rfl,t⟩
      · exact avoid_four.mp g.2 i j k l p t
      · exact h (.inr ⟨i,j,k,t,p⟩)

theorem one_snoc : one P (w ++ [x]) y ↔ one P w y ∨ two P w x y := by
  constructor
  · rintro (⟨a,s,l⟩|⟨a,b,c,s,p⟩)
    · rcases (snoc_sublist (u := [y]) (x := a)).mp s with t|⟨rfl,t⟩
      · exact .inl (.inl ⟨a,t,l⟩)
      · exact .inr (.inl ⟨singleton_sublist.mp t,l⟩)
    · rcases (snoc_sublist (u := [a,b]) (x := c)).mp s with t|⟨rfl,t⟩
      · exact .inl (.inr ⟨a,b,c,t,p⟩)
      · exact .inr (.inr ⟨a,b,t,p⟩)
  · rintro ((⟨a,t,l⟩|⟨a,b,c,t,p⟩)|(⟨m,l⟩|⟨a,b,t,p⟩))
    · exact .inl ⟨a,sublist_append_of_sublist_left t,l⟩
    · exact .inr ⟨a,b,c,sublist_append_of_sublist_left t,p⟩
    · exact .inl ⟨x,(singleton_sublist.mpr m).append (.refl [x]),l⟩
    · exact .inr ⟨a,b,x,t.append (.refl [x]),p⟩

theorem two_snoc : two P (w ++ [x]) y z ↔ two P w y z ∨ three P w x y z := by
  constructor
  · rintro (⟨m,l⟩|⟨a,b,s,p⟩)
    · rcases mem_append.mp m with t|t
      · exact .inl (.inl ⟨t,l⟩)
      · obtain rfl := mem_singleton.mp t
        exact .inr (.inl ⟨rfl,l⟩)
    · rcases (snoc_sublist (u := [a]) (x := b)).mp s with t|⟨rfl,t⟩
      · exact .inl (.inr ⟨a,b,t,p⟩)
      · exact .inr (.inr ⟨a,singleton_sublist.mp t,p⟩)
  · rintro ((⟨m,l⟩|⟨a,b,t,p⟩)|(⟨rfl,l⟩|⟨a,m,p⟩))
    · exact .inl ⟨mem_append.mpr (.inl m),l⟩
    · exact .inr ⟨a,b,sublist_append_of_sublist_left t,p⟩
    · exact .inl ⟨by simp,l⟩
    · exact .inr ⟨a,x,(singleton_sublist.mpr m).append (.refl [x]),p⟩

theorem three_snoc : three P (w ++ [x]) y z i ↔ three P w y z i ∨ P x y z i := by
  simp only [three,mem_append,mem_singleton]
  constructor
  · rintro (l|⟨a,m|rfl,t⟩)
    · exact .inl (.inl l)
    · exact .inl (.inr ⟨a,m,t⟩)
    · exact .inr t
  · rintro ((l|⟨a,m,t⟩)|p)
    · exact .inl l
    · exact .inr ⟨a,.inl m,t⟩
    · exact .inr ⟨x,.inr rfl,p⟩

end Wilf.Census

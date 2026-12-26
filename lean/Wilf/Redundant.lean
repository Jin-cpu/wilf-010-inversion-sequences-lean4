import Wilf.Alphabet

namespace Wilf.Quad
open List

def Has010 (p : Quad) :=
  (p.a = p.c ∧ p.a < p.b) ∨ (p.a = p.d ∧ p.a < p.b) ∨
  (p.a = p.d ∧ p.a < p.c) ∨ (p.b = p.d ∧ p.b < p.c)

private theorem triple4 (x y a b c d : Nat) :
    [x,y,x] <+ [a,b,c,d] ↔
    (x = a ∧ y = b ∧ x = c) ∨ (x = a ∧ y = b ∧ x = d) ∨
    (x = a ∧ y = c ∧ x = d) ∨ (x = b ∧ y = c ∧ x = d) := by
  simp [sublist_cons_iff]
  grind

theorem has_iff (p : Quad) : p.Has010 ↔ ¬ Clean p.word := by
  constructor
  · intro q h
    rcases q with ⟨e,l⟩|⟨e,l⟩|⟨e,l⟩|⟨e,l⟩
    · exact h _ _ l ((triple4 _ _ _ _ _ _).mpr (.inl ⟨rfl,rfl,e⟩))
    · exact h _ _ l ((triple4 _ _ _ _ _ _).mpr (.inr (.inl ⟨rfl,rfl,e⟩)))
    · exact h _ _ l ((triple4 _ _ _ _ _ _).mpr (.inr (.inr (.inl ⟨rfl,rfl,e⟩))))
    · exact h _ _ l ((triple4 _ _ _ _ _ _).mpr (.inr (.inr (.inr ⟨rfl,rfl,e⟩))))
  · intro n
    apply Classical.byContradiction
    intro h
    apply n
    intro i j lt s
    have f := (triple4 i j p.a p.b p.c p.d).mp s
    unfold Has010 at h
    omega

theorem no_occurrence {p : Quad} (r : p.Has010) (w : Word) (clean : Clean w) : Avoid p.pat w := by
  apply avoid_four.mpr
  intro a b c d pat sub
  have f := (order_iff p a b c d).mp pat
  have t : (⟨a,b,c,d⟩ : Quad).Has010 := by
    obtain ⟨ab,ac,bc,ad,bd,_⟩ := f
    rcases r with ⟨e,l⟩|⟨e,l⟩|⟨e,l⟩|⟨e,l⟩
    · exact .inl ⟨ac.2.mp e,ab.1.mp l⟩
    · exact .inr (.inl ⟨ad.2.mp e,ab.1.mp l⟩)
    · exact .inr (.inr (.inl ⟨ad.2.mp e,ac.1.mp l⟩))
    · exact .inr (.inr (.inr ⟨bd.2.mp e,bc.1.mp l⟩))
  exact (has_iff _).mp t (clean.sub sub)

theorem redundant {p : Quad} (r : p.Has010) : Equivalent p.pat (fun _ => False) := by
  apply congr_avoid
  intro w _ clean
  exact ⟨fun _ _ _ h => h,fun _ => no_occurrence r w clean⟩

theorem redundant_eq {p q : Quad} (r : p.Has010) (s : q.Has010) : p.WilfEq q :=
  (redundant r).trans (redundant s).symm

end Wilf.Quad

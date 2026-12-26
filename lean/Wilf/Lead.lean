import Wilf.Fill

namespace Wilf
open List

theorem Equivalent.symm {p q : Property} (e : Equivalent p q) : Equivalent q p :=
  fun n => (e n).symm

theorem Equivalent.trans {p q r : Property} (e : Equivalent p q) (f : Equivalent q r) :
    Equivalent p r := fun n => (e n).trans (f n)

theorem congr_avoid {p q : Property}
    (h : ∀ w, Bounded 1 w → Clean w → (Avoid p w ↔ Avoid q w)) : Equivalent p q := by
  intro n
  apply Nat.le_antisymm
  · apply injection n id id
    rintro w ⟨l,b,c,t⟩
    exact ⟨⟨l,b,c,(h w b c).mp t⟩,rfl⟩
  · apply injection n id id
    rintro w ⟨l,b,c,t⟩
    exact ⟨⟨l,b,c,(h w b c).mpr t⟩,rfl⟩

abbrev Triple := Nat → Nat → Nat → Prop
def Three (r : Triple) : Property := fun w => ∃ a b c, w = [a,b,c] ∧ r a b c

theorem avoid_three {r : Triple} {w : Word} :
    Avoid (Three r) w ↔ ∀ a b c, r a b c → ¬ [a,b,c] <+ w := by
  constructor
  · exact fun h a b c p s => h _ s ⟨a,b,c,rfl,p⟩
  · rintro h _ s ⟨a,b,c,rfl,p⟩
    exact h a b c p s

def Lead (r : Triple) := Four fun a b c d => a < b ∧ a < c ∧ a < d ∧ r b c d

/-- In a clean inversion sequence a positive first letter of a triple has a
zero before it, and every letter after it is positive. -/
theorem lead (r : Triple) (pos : ∀ b c d, r b c d → 0 < b) :
    Equivalent (Lead r) (Three r) := by
  apply congr_avoid
  intro w h cw
  unfold Lead
  rw [avoid_four,avoid_three]
  constructor
  · intro t b c d p s
    have pb := pos b c d p
    cases w with
    | nil => simp at s
    | cons a u =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.1)
      subst a
      have z : [b,c,d] <+ u := by
        rcases sublist_cons_iff.mp s with m|⟨v,e,_⟩
        · exact m
        · have eq := (cons.inj e).1
          omega
      have nz : ∀ i ∈ [c,d], 0 < i := by
        intro i m
        apply Nat.pos_of_ne_zero
        intro eq
        have q : [0] <+ [c,d] := singleton_sublist.mpr (eq ▸ m)
        exact cw 0 b pb (((q.cons_cons b).trans z).cons_cons 0)
      exact t 0 b c d ⟨pb,nz c (by simp),nz d (by simp),p⟩ (z.cons_cons 0)
  · rintro t a b c d ⟨_,_,_,p⟩ s
    exact t b c d p (((Sublist.refl _).cons a).trans s)

open Tail

def p0312 := Lead (fun b c d => c < d ∧ d < b)
def p0321 := Lead (fun b c d => d < c ∧ c < b)

theorem single_pat (d : Bool) :
    Pat (fun w => ∃ i, w = [i]) d =
    Three (fun i x y => x < i ∧ y < i ∧ ¬ Tail.Ord d x y) := by
  funext w
  apply propext
  constructor
  · rintro ⟨_,x,y,rfl,_,⟨i,rfl⟩,f,g,e⟩
    exact ⟨i,x,y,rfl,f _ (by simp),g _ (by simp),e⟩
  · rintro ⟨i,x,y,rfl,f,g,e⟩
    exact ⟨[i],x,y,rfl,by simp,⟨i,rfl⟩,by simp [f],by simp [g],e⟩

theorem wilf0312 : Equivalent p0312 p0321 := by
  unfold p0312 p0321
  apply (lead _ (by intros; omega)).trans
  refine Equivalent.trans ?_ (lead _ (by intros; omega)).symm
  have e := swap_tails (fun w => ∃ i, w = [i])
  rw [single_pat,single_pat] at e
  refine Eq.mp ?_ e
  congr 2
  all_goals
    funext a b c
    apply propext
    simp [Tail.Ord]
    omega

#print axioms Tail.swap_tails
#print axioms wilf0312
end Wilf

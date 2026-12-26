import Wilf.Strong
import Wilf.Eight
import Wilf.Redundant

namespace Wilf.Quad
open List Occ
def StrongEq (p q : Quad) := Strong p.pat q.pat
noncomputable def N (p : Quad) := dist p.pat

theorem StrongEq.refl (p : Quad) : StrongEq p p := Strong.refl _
theorem StrongEq.symm {p q : Quad} (h : p.StrongEq q) : q.StrongEq p :=
  Strong.symm h
theorem StrongEq.trans {p q r : Quad} (h : p.StrongEq q) (g : q.StrongEq r) :
    p.StrongEq r := Strong.trans h g

theorem strong_red {p q : Quad} (a : p.Has010) (b : q.Has010) : p.StrongEq q :=
  of_redundant (no_occurrence a) (no_occurrence b)

theorem strong1101 : StrongEq (⟨1,1,0,1⟩ : Quad) (⟨1,0,1,1⟩ : Quad) := by
  rw [StrongEq,pat1101,pat1011]
  have eq : p1011 = fun w => p1101 w.reverse := by
    funext w
    apply propext
    constructor
    · rintro ⟨a,b,c,d,rfl,rfl,rfl,h⟩
      exact ⟨a,a,b,a,rfl,rfl,rfl,h⟩
    · rintro ⟨a,b,c,d,e,rfl,rfl,h⟩
      exact ⟨a,c,a,a,by simpa using congrArg List.reverse e,rfl,rfl,h⟩
  rw [eq]
  apply Occ.reflect
  rintro _ ⟨a,b,c,d,rfl,_,rfl,_⟩
  exact ⟨a,_,[a,b,c],rfl,rfl⟩

theorem strong2012 : StrongEq (⟨2,0,1,2⟩ : Quad) (⟨2,1,0,2⟩ : Quad) := by
  rw [StrongEq,pat2012,pat2102]
  have eq : p2102 = fun w => p2012 w.reverse := by
    funext w
    apply propext
    constructor
    · rintro ⟨a,b,c,d,rfl,rfl,h,k⟩
      exact ⟨a,c,b,a,rfl,rfl,h,k⟩
    · rintro ⟨a,b,c,d,e,rfl,h,k⟩
      exact ⟨a,c,b,a,by simpa using congrArg List.reverse e,rfl,h,k⟩
  rw [eq]
  apply Occ.reflect
  rintro _ ⟨a,b,c,d,rfl,rfl,_⟩
  exact ⟨a,_,[a,b,c],rfl,rfl⟩

#print axioms strong1101
#print axioms strong2012
end Wilf.Quad

import Wilf.Classification

/-! Fast executable classification, justified by the classification theorem.
No DP evaluation is needed after the table has itself been proved. -/
namespace Wilf.Quad
open List

def fits (p q : Quad) : Bool := p.test q.a q.b q.c q.d

theorem fits_iff (p q : Quad) : p.fits q = true ↔ p.pat = q.pat := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,⟨k,l⟩,⟨m,n⟩,⟨r,s⟩,⟨t,u⟩,⟨v,w⟩⟩ :=
      (order_iff p q.a q.b q.c q.d).mp h
    apply pat_congr
    intro a b c d
    simp only [Census.asRule,order_iff,i,j,k,l,m,n,r,s,t,u,v,w]
  · intro e
    have sub : q.pat q.word := ⟨q.a,q.b,q.c,q.d,rfl,by
      change q.fits q = true
      simp [fits,order_iff]⟩
    rw [← e] at sub
    obtain ⟨a,b,c,d,f,t⟩ := sub
    simp [word] at f
    obtain ⟨rfl,rfl,rfl,rfl⟩ := f
    exact t

def inRow (p : Quad) (r : Row) := r.group.any p.fits

theorem found (p : Quad) : (rows.find? p.inRow).isSome := by
  obtain ⟨q,hq,e⟩ := normalize p
  obtain ⟨r,hr,m⟩ := locate hq
  exact find?_isSome.mpr ⟨r,hr,any_eq_true.mpr ⟨q,m,(fits_iff _ _).mpr e⟩⟩

def classify (p : Quad) : Row := (rows.find? p.inRow).get p.found

theorem classify_spec (p : Quad) :
    p.classify ∈ rows ∧ p.WilfEq p.classify.rep ∧ p.classify.value = p.A 12 ∧
    ∀ q : Quad, q.Standard → (q ∈ p.classify.group ↔ p.WilfEq q) := by
  have k : rows.find? p.inRow = some p.classify := (Option.some_get p.found).symm
  have h := mem_of_find?_eq_some k
  have y := find?_some k
  unfold inRow at y
  obtain ⟨q,m,f⟩ := any_eq_true.mp y
  have same : p.WilfEq p.classify.rep := by
    rw [WilfEq,(fits_iff _ _).mp f]
    exact same_row h m
  refine ⟨h,same,((same 12).trans (all_rows.get _ h).1).symm,?_⟩
  intro s hs
  rw [row_exact h hs]
  exact ⟨fun a => same.trans a.symm,fun b => b.symm.trans same⟩

def equivalentB (p q : Quad) := Nat.beq p.classify.value q.classify.value

theorem equivalentB_iff (p q : Quad) : equivalentB p q = true ↔ p.WilfEq q := by
  rw [equivalentB,Nat.beq_eq,(classify_spec p).2.2.1,(classify_spec q).2.2.1,criterion]

instance (p q : Quad) : Decidable (p.WilfEq q) :=
  decidable_of_iff _ (equivalentB_iff p q)

/-- These examples exercise the executable classifier, including labels outside 0–3. -/
example : (⟨7,2,7,5⟩ : Quad).WilfEq ⟨2,1,2,0⟩ := by decide +kernel
example : ¬ (⟨3,0,1,2⟩ : Quad).WilfEq ⟨3,2,0,1⟩ := by decide +kernel

#print axioms classify_spec
#print axioms equivalentB_iff
end Wilf.Quad

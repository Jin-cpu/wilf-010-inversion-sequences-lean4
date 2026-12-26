import Wilf.Lookup
import Wilf.StrongClass

namespace Wilf.Quad
open List Occ

def inSRow (p : Quad) (r : SRow) := r.group.any p.fits

theorem sFound (p : Quad) : (sRows.find? p.inSRow).isSome := by
  obtain ⟨q,hq,e⟩ := normalize p
  obtain ⟨r,hr,m⟩ := sLocate hq
  exact find?_isSome.mpr ⟨r,hr,any_eq_true.mpr ⟨q,m,(fits_iff _ _).mpr e⟩⟩

def classifyStrong (p : Quad) : SRow := (sRows.find? p.inSRow).get p.sFound

theorem classifyStrong_spec (p : Quad) :
    p.classifyStrong ∈ sRows ∧ p.StrongEq p.classifyStrong.rep ∧
    p.classifyStrong.code = p.mark ∧
    ∀ q : Quad, q.Standard → (q ∈ p.classifyStrong.group ↔ p.StrongEq q) := by
  have k : sRows.find? p.inSRow = some p.classifyStrong := (Option.some_get p.sFound).symm
  have h := mem_of_find?_eq_some k
  have y := find?_some k
  unfold inSRow at y
  obtain ⟨q,m,f⟩ := any_eq_true.mp y
  have same : p.StrongEq p.classifyStrong.rep := by
    rw [StrongEq,(fits_iff _ _).mp f]
    exact sSame h m
  refine ⟨h,same,(same.mark_eq.trans (keyS h)).symm,?_⟩
  intro s hs
  rw [sExact h hs]
  exact ⟨fun a => same.trans a.symm,fun b => b.symm.trans same⟩

def strongB (p q : Quad) := Nat.beq p.classifyStrong.code q.classifyStrong.code

theorem strongB_iff (p q : Quad) : strongB p q = true ↔ p.StrongEq q := by
  rw [strongB,Nat.beq_eq,(classifyStrong_spec p).2.2.1,
      (classifyStrong_spec q).2.2.1,strong_criterion]

instance (p q : Quad) : Decidable (p.StrongEq q) :=
  decidable_of_iff _ (strongB_iff p q)

example : (⟨9,2,5,9⟩ : Quad).StrongEq ⟨2,1,0,2⟩ := by decide +kernel
example : ¬ (⟨2,0,2,1⟩ : Quad).StrongEq ⟨2,1,2,0⟩ := by decide +kernel
example : (⟨3,2,0,1⟩ : Quad).WilfEq ⟨3,2,1,0⟩ ∧
    ¬ (⟨3,2,0,1⟩ : Quad).StrongEq ⟨3,2,1,0⟩ := by decide +kernel

#print axioms classifyStrong_spec
#print axioms strongB_iff
end Wilf.Quad

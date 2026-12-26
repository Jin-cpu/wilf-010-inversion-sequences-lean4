import Wilf.Patterns
import Wilf.Ranks

namespace Wilf.Quad
open List

def box (n : Nat) : List Quad :=
  (range n).flatMap fun a => (range n).flatMap fun b =>
  (range n).flatMap fun c => (range n).map fun d => ⟨a,b,c,d⟩

def standardB (p : Quad) : Bool :=
  p.word.all fun i => (range i).all fun j => p.word.contains j

def standards : List Quad := (box 4).filter standardB

theorem mem_box {n : Nat} {p : Quad} : p ∈ box n ↔ ∀ i ∈ p.word, i < n := by
  obtain ⟨a,b,c,d⟩ := p
  simp [box,mem_flatMap,mem_map,word]
  exact ⟨fun ⟨_,la,_,lb,_,lc,_,ld,rfl,rfl,rfl,rfl⟩ => ⟨la,lb,lc,ld⟩,
    fun ⟨la,lb,lc,ld⟩ => ⟨a,la,b,lb,c,lc,d,ld,rfl,rfl,rfl,rfl⟩⟩

theorem standardB_iff {p : Quad} : p.standardB = true ↔ p.Standard := by
  simp [standardB,Standard]

theorem Standard.bound {p : Quad} (h : p.Standard) : ∀ i ∈ p.word, i < 4 := by
  intro i hi
  have sub : range (i+1) ⊆ p.word := by
    intro j m
    have l := mem_range.mp m
    by_cases e : j = i
    · exact e.symm ▸ hi
    · exact h _ hi _ (by omega)
  have f := nodup_range.length_le_of_subset sub
  simpa [word,Nat.lt_iff_add_one_le] using f

theorem all_standard {p : Quad} : p ∈ standards ↔ p.Standard := by
  rw [standards,mem_filter,mem_box,standardB_iff]
  exact ⟨And.right,fun h => ⟨h.bound,h⟩⟩

set_option maxHeartbeats 0 in
theorem standards_size : standards.Nodup ∧ standards.length = 75 := by decide +kernel

theorem map_pat (p : Quad) (f : Nat → Nat) (h : Gap.Inc f p.word) :
    p.pat = (⟨f p.a,f p.b,f p.c,f p.d⟩ : Quad).pat := by
  apply pat_congr
  intro a b c d
  have eq : ∀ i ∈ p.word, ∀ j ∈ p.word, f i = f j ↔ i = j :=
    fun _ m _ n => ⟨h.inj m n,congrArg _⟩
  have ma : p.a ∈ p.word := by simp [word]
  have mb : p.b ∈ p.word := by simp [word]
  have mc : p.c ∈ p.word := by simp [word]
  have md : p.d ∈ p.word := by simp [word]
  simp only [Census.asRule,order_iff,h.iff ma mb,h.iff ma mc,h.iff ma md,
    h.iff mb mc,h.iff mb md,h.iff mc md,eq _ ma _ mb,eq _ ma _ mc,eq _ ma _ md,
    eq _ mb _ mc,eq _ mb _ md,eq _ mc _ md]

/-- Every quadruple over the naturals admits a standard representative. -/
theorem normalize (p : Quad) : ∃ q : Quad, q.Standard ∧ p.pat = q.pat := by
  obtain ⟨f,h,s⟩ := Gap.rename_into p.word (pairwise_lt_range (n := Gap.card p.word))
    length_range.symm
  refine ⟨⟨f p.a,f p.b,f p.c,f p.d⟩,?_,p.map_pat f h⟩
  intro i m j l
  have a := mem_range.mp ((s i).mp m)
  exact (s j).mpr (mem_range.mpr (by omega))

end Wilf.Quad

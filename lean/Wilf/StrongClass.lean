import Wilf.StrongVerified
import Wilf.Early
import Wilf.Classification

namespace Wilf.Quad
open List Occ
variable {p q : Quad} {r s : SRow}

/-- A natural-number key formed only from the counts with one and two hits. -/
noncomputable def mark (p : Quad) := 2 * p.N 10 1 + p.N 10 2

theorem StrongEq.mark_eq (h : StrongEq p q) : p.mark = q.mark := by
  have a : p.N 10 1 = q.N 10 1 := h 10 1
  have b : p.N 10 2 = q.N 10 2 := h 10 2
  rw [mark,mark,a,b]

theorem sSame (h : r ∈ sRows) (m : p ∈ r.group) : p.StrongEq r.rep := by
  rcases mem_cons.mp m with rfl|t
  · exact StrongEq.refl _
  · exact (sChecked.get _ h).2 _ t

theorem sEntry (h : r ∈ sRows) (m : p ∈ r.group) :
    p.N 10 1 = r.n1 ∧ p.N 10 2 = r.n2 := by
  have e : (r.rep.N 10 1,r.rep.N 10 2) = (r.n1,r.n2) :=
    (duo_correct _).symm.trans (sChecked.get _ h).1
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact ⟨(sSame h m 10 1).trans a,(sSame h m 10 2).trans b⟩

theorem keyS (h : r ∈ sRows) : r.rep.mark = r.code := by
  obtain ⟨a,b⟩ := sEntry h (show r.rep ∈ r.group from mem_cons_self)
  rw [mark,a,b,SRow.code]

private theorem key_inj {i j : Nat} (a : i < sRows.length) (b : j < sRows.length)
    (v : sRows[i].code = sRows[j].code) : i = j := by
  have f : i < (sRows.map SRow.code).length := by rw [length_map]; exact a
  have g : j < (sRows.map SRow.code).length := by rw [length_map]; exact b
  apply sDistinct.eq_of_getElem_eq f g
  simp only [sKeys,getElem_map,v]

theorem sUnique (a : r ∈ sRows) (b : s ∈ sRows) (v : r.code = s.code) : r = s := by
  obtain ⟨i,ai,rfl⟩ := mem_iff_getElem.mp a
  obtain ⟨j,bj,rfl⟩ := mem_iff_getElem.mp b
  obtain rfl := key_inj ai bj v
  rfl

theorem sLocate (h : p.Standard) : ∃ r ∈ sRows, p ∈ r.group :=
  mem_flatMap.mp ((sCoverage p).mpr h)

theorem sRepresented (p : Quad) : ∃ r ∈ sRows, p.StrongEq r.rep := by
  obtain ⟨q,hq,e⟩ := normalize p
  obtain ⟨r,h,m⟩ := sLocate hq
  refine ⟨r,h,?_⟩
  rw [StrongEq,e]
  exact sSame h m

theorem strong_criterion (p q : Quad) : p.StrongEq q ↔ p.mark = q.mark := by
  refine ⟨StrongEq.mark_eq,fun e => ?_⟩
  obtain ⟨r,hr,er⟩ := sRepresented p
  obtain ⟨s,hs,es⟩ := sRepresented q
  have a := er.mark_eq.trans (keyS hr)
  have b := es.mark_eq.trans (keyS hs)
  obtain rfl := sUnique hr hs (a.symm.trans (e.trans b))
  exact er.trans es.symm

theorem strong_two (p q : Quad) : p.StrongEq q ↔
    (p.N 10 1 = q.N 10 1 ∧ p.N 10 2 = q.N 10 2) := by
  refine ⟨fun e => ⟨e 10 1,e 10 2⟩,fun ⟨a,b⟩ => (strong_criterion _ _).mpr ?_⟩
  rw [mark,mark,a,b]

theorem sExact (h : r ∈ sRows) (sp : p.Standard) :
    p ∈ r.group ↔ p.StrongEq r.rep := by
  refine ⟨sSame h,fun e => ?_⟩
  obtain ⟨s,hs,m⟩ := sLocate sp
  have v := e.mark_eq.trans (keyS h)
  have w := (sSame hs m).mark_eq.trans (keyS hs)
  obtain rfl := sUnique h hs (v.symm.trans w)
  exact m

theorem strong_class_iff (hp : p.Standard) (hq : q.Standard) :
    p.StrongEq q ↔ ∃ r ∈ sRows, p ∈ r.group ∧ q ∈ r.group := by
  constructor
  · intro e
    obtain ⟨r,h,m⟩ := sLocate hp
    exact ⟨r,h,m,(sExact h hq).mpr (e.symm.trans (sSame h m))⟩
  · rintro ⟨r,h,m,k⟩
    exact (sSame h m).trans (sSame h k).symm

def DecidesStrong (n : Nat) :=
  ∀ p q : Quad, p.Standard → q.Standard → (p.StrongEq q ↔ ∀ k, p.N n k = q.N n k)

theorem weak_fail : ¬ (⟨3,0,1,2⟩ : Quad).StrongEq ⟨3,2,0,1⟩ :=
  fun h => not_wilf3012 (Strong.wilf h)

theorem least_strong : DecidesStrong 10 ∧ ∀ n, DecidesStrong n → 10 ≤ n := by
  refine ⟨fun p q _ _ => ⟨fun e k => e 10 k,fun h =>
    (strong_two p q).mpr ⟨h 1,h 2⟩⟩,fun n h => ?_⟩
  exact Nat.le_of_not_lt (fun l => weak_fail
    ((h _ _ std3012 std3201).mpr (early n l)))

theorem strong_prefix_iff (m : Nat) :
    (∀ p q : Quad, p.Standard → q.Standard →
      (p.StrongEq q ↔ ∀ n ≤ m, ∀ k, p.N n k = q.N n k)) ↔ 10 ≤ m := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    exact weak_fail ((h _ _ std3012 std3201).mpr (fun n k => early n (by omega)))
  · exact fun l p q hp hq => ⟨fun e n _ k => e n k,
      fun f => (least_strong.1 p q hp hq).mpr (f 10 l)⟩

def sAt (i : Fin 59) : SRow := sRows[i.val]'(by rw [sSizes.1]; exact i.isLt)
theorem sAt_mem (i : Fin 59) : sAt i ∈ sRows := getElem_mem _

def sClassAt (i : Fin 59) : Quot StrongEq := Quot.mk StrongEq (sAt i).rep

noncomputable def sQuotientValue : Quot StrongEq → Nat :=
  Quot.lift mark (fun _ _ e => StrongEq.mark_eq e)

theorem exactly59 :
    (∀ i j, sClassAt i = sClassAt j → i = j) ∧
    (∀ c : Quot StrongEq, ∃ i, sClassAt i = c) := by
  constructor
  · intro i j eq
    have e : (sAt i).rep.mark = (sAt j).rep.mark := congrArg sQuotientValue eq
    rw [keyS (sAt_mem i),keyS (sAt_mem j)] at e
    apply Fin.ext
    exact key_inj (by rw [sSizes.1]; exact i.isLt)
      (by rw [sSizes.1]; exact j.isLt) e
  · intro c
    refine Quot.inductionOn c ?_
    intro p
    obtain ⟨r,h,e⟩ := sRepresented p
    obtain ⟨i,hi,rfl⟩ := mem_iff_getElem.mp h
    exact ⟨⟨i,by rw [sSizes.1] at hi; exact hi⟩,Quot.sound e.symm⟩

theorem strong_classification :
    sRows.length = 59 ∧ sSize 1 = 56 ∧ sSize 2 = 2 ∧ sSize 15 = 1 ∧
    sFlat.Nodup ∧ (∀ p, p ∈ sFlat ↔ p.Standard) ∧
    (∀ r ∈ sRows, ∀ p : Quad, p.Standard → (p ∈ r.group ↔ p.StrongEq r.rep)) ∧
    (∀ r ∈ sRows, ∀ p ∈ r.group, p.N 10 1 = r.n1 ∧ p.N 10 2 = r.n2) ∧
    (∀ p q : Quad, p.StrongEq q ↔ p.mark = q.mark) ∧
    DecidesStrong 10 ∧ ∀ n, DecidesStrong n → 10 ≤ n := by
  obtain ⟨n,_,a,b,c⟩ := sSizes
  exact ⟨n,a,b,c,sNoRepeat,sCoverage,fun _ h _ hp => sExact h hp,
    fun _ h _ m => sEntry h m,strong_criterion,least_strong⟩

#print axioms strong_classification
#print axioms exactly59
#print axioms strong_prefix_iff
end Wilf.Quad

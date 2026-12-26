import Wilf.Verified

/-! Main results. A row is exactly one Wilf class on standardized patterns.
The one-coefficient decision criterion also works on arbitrary labels. -/
namespace Wilf.Quad
open List
variable {r s : Row} {p q : Quad}

theorem same_row (h : r ∈ rows) (m : p ∈ r.group) : p.WilfEq r.rep := by
  rcases mem_cons.mp m with rfl|t
  · exact WilfEq.refl _
  · exact (all_rows.get _ h).2 _ t

theorem row_count (h : r ∈ rows) (m : p ∈ r.group) : p.A 12 = r.value :=
  Eq.trans (same_row h m 12) (all_rows.get _ h).1

private theorem injective_indices {i j : Nat} (a : i < rows.length) (b : j < rows.length)
    (v : rows[i].value = rows[j].value) : i = j := by
  have f : i < (rows.map Row.value).length := by rw [length_map]; exact a
  have g : j < (rows.map Row.value).length := by rw [length_map]; exact b
  apply distinct_keys.eq_of_getElem_eq f g
  simp only [keys,getElem_map,v]

theorem key_unique (a : r ∈ rows) (b : s ∈ rows) (v : r.value = s.value) : r = s := by
  obtain ⟨i,ai,rfl⟩ := mem_iff_getElem.mp a
  obtain ⟨j,bj,rfl⟩ := mem_iff_getElem.mp b
  obtain rfl := injective_indices ai bj v
  rfl

theorem locate (h : p.Standard) : ∃ r ∈ rows, p ∈ r.group :=
  mem_flatMap.mp ((coverage p).mpr h)

theorem represented (p : Quad) : ∃ r ∈ rows, p.WilfEq r.rep := by
  obtain ⟨q,hq,e⟩ := normalize p
  obtain ⟨r,h,m⟩ := locate hq
  refine ⟨r,h,?_⟩
  rw [WilfEq,e]
  exact same_row h m

/-- A single count is both necessary and sufficient. No normalization premise. -/
theorem criterion (p q : Quad) : p.WilfEq q ↔ p.A 12 = q.A 12 := by
  refine ⟨fun h => h 12,fun e => ?_⟩
  obtain ⟨r,hr,er⟩ := represented p
  obtain ⟨s,hs,es⟩ := represented q
  have a : p.A 12 = r.value := Eq.trans (er 12) (all_rows.get _ hr).1
  have b : q.A 12 = s.value := Eq.trans (es 12) (all_rows.get _ hs).1
  obtain rfl := key_unique hr hs (a.symm.trans (e.trans b))
  exact er.trans es.symm

theorem row_exact (h : r ∈ rows) (sp : p.Standard) :
    p ∈ r.group ↔ p.WilfEq r.rep := by
  refine ⟨same_row h,fun e => ?_⟩
  obtain ⟨s,hs,m⟩ := locate sp
  have v : p.A 12 = r.value := Eq.trans (e 12) (all_rows.get _ h).1
  obtain rfl := key_unique h hs (v.symm.trans (row_count hs m))
  exact m

theorem class_iff (hp : p.Standard) (hq : q.Standard) :
    p.WilfEq q ↔ ∃ r ∈ rows, p ∈ r.group ∧ q ∈ r.group := by
  constructor
  · intro e
    obtain ⟨r,h,m⟩ := locate hp
    exact ⟨r,h,m,(row_exact h hq).mpr (e.symm.trans (same_row h m))⟩
  · rintro ⟨r,h,m,k⟩
    exact (same_row h m).trans (same_row h k).symm

theorem redundant_class (hp : p.Standard) : ¬ Clean p.word ↔ p.A 12 = 6890723 := by
  obtain ⟨r,h,m⟩ := locate hp
  rw [← has_iff,row_count h m,red_spec h m]

def DecidesAt (n : Nat) :=
  ∀ p q : Quad, p.Standard → q.Standard → (p.WilfEq q ↔ p.A n = q.A n)

theorem std3012 : (⟨3,0,1,2⟩ : Quad).Standard := standardB_iff.mp (by decide)
theorem std3201 : (⟨3,2,0,1⟩ : Quad).Standard := standardB_iff.mp (by decide)

/-- Sharp even among tests allowed to consult all earlier coefficients. -/
theorem prefix_iff (m : Nat) :
    (∀ p q : Quad, p.Standard → q.Standard →
      (p.WilfEq q ↔ ∀ n ≤ m, p.A n = q.A n)) ↔ 12 ≤ m := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    exact not_wilf3012 ((h _ _ std3012 std3201).mpr (fun n k => agree11 n (by omega)))
  · exact fun l p q _ _ => ⟨fun e n _ => e n,fun f => (criterion p q).mpr (f 12 l)⟩

theorem least_test : DecidesAt 12 ∧ ∀ n, DecidesAt n → 12 ≤ n := by
  refine ⟨fun p q _ _ => criterion p q,fun n h => ?_⟩
  exact Nat.le_of_not_lt (fun l => not_wilf3012
    ((h _ _ std3012 std3201).mpr (agree11 n l)))

/-- A genuine bijection between Fin 53 and the quotient by Wilf equivalence. -/
def atRow (i : Fin 53) : Row := rows[i.val]'(by rw [row_sizes.1]; exact i.isLt)

theorem at_mem (i : Fin 53) : atRow i ∈ rows := getElem_mem _

def classAt (i : Fin 53) : Quot WilfEq := Quot.mk WilfEq (atRow i).rep

noncomputable def quotientValue : Quot WilfEq → Nat :=
  Quot.lift (fun p : Quad => p.A 12) (fun _ _ e => e 12)

theorem exactly53 :
    (∀ i j, classAt i = classAt j → i = j) ∧
    (∀ c : Quot WilfEq, ∃ i, classAt i = c) := by
  constructor
  · intro i j eq
    have e : (atRow i).rep.A 12 = (atRow j).rep.A 12 := congrArg quotientValue eq
    rw [(all_rows.get _ (at_mem i)).1,(all_rows.get _ (at_mem j)).1] at e
    apply Fin.ext
    exact injective_indices (by rw [row_sizes.1]; exact i.isLt)
      (by rw [row_sizes.1]; exact j.isLt) e
  · intro c
    refine Quot.inductionOn c ?_
    intro p
    obtain ⟨r,h,e⟩ := represented p
    obtain ⟨i,hi,rfl⟩ := mem_iff_getElem.mp h
    exact ⟨⟨i,by rw [row_sizes.1] at hi; exact hi⟩,Quot.sound e.symm⟩

/-- A partition of exactly the 75 standardized patterns, with sizes and values. -/
theorem classification :
    standards.Nodup ∧ standards.length = 75 ∧
    rows.length = 53 ∧ sizeCount 1 = 44 ∧ sizeCount 2 = 8 ∧ sizeCount 15 = 1 ∧
    flat.Nodup ∧ (∀ p, p ∈ flat ↔ p.Standard) ∧
    (∀ r ∈ rows, ∀ p : Quad, p.Standard → (p ∈ r.group ↔ p.WilfEq r.rep)) ∧
    (∀ r ∈ rows, ∀ p ∈ r.group, p.A 12 = r.value) ∧
    (∀ p q : Quad, p.WilfEq q ↔ p.A 12 = q.A 12) ∧
    DecidesAt 12 ∧ ∀ n, DecidesAt n → 12 ≤ n := by
  obtain ⟨n,_,a,b,c⟩ := row_sizes
  exact ⟨standards_size.1,standards_size.2,n,a,b,c,no_repetitions,coverage,
    fun _ h _ hp => row_exact h hp,fun _ h _ m => row_count h m,criterion,least_test⟩

#print axioms classification
#print axioms exactly53
#print axioms prefix_iff
#print axioms redundant_class
end Wilf.Quad

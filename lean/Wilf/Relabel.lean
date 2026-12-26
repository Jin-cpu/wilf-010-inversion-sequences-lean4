import Wilf.Assign

namespace Wilf.Gap
open List Tail
variable {x k : Nat} {a b u v : Word} {f h : Nat → Nat}

private theorem bound_down (b : Bounded k (u.map f))
    (small : ∀ i ∈ u, h i = f i ∨ h i < k) : Bounded k (u.map h) := by
  induction u generalizing k with
  | nil => trivial
  | cons x u ih =>
    refine ⟨?_,ih b.2 ?_⟩
    · have t := small x (by simp)
      have p : f x < k := b.1
      omega
    · intro i m
      exact (small i (mem_cons_of_mem _ m)).imp_right Nat.lt_succ_of_lt

private theorem same_rank (i : Inc f u) (m : x ∈ u) (s : Same (u.map f) v) :
    rank x u = rank (f x) v := by
  rw [← i.rank_map m]
  exact card_same (fun z => by simp only [mem_low,s z])

private theorem same_cons (x : Nat) (m : Same u v) : Same (x::u) (x::v) :=
  fun i => by simp only [mem_cons,m i]

private theorem same_cat {w : Word} (m : Same u v) (n : Same a b)
    (z : Same (u ++ a) w) : Same w (v ++ b) := by
  intro i
  rw [← z i,mem_append,mem_append,m i,n i]

/-- Transport a common code to an arbitrary ordered alphabet. The map f lets
the induction change alphabets at a split without changing the source word. -/
theorem transport (d e : Bool) (n : Nat) (u : Word) (size : u.length ≤ n)
    (good : Good d u) (f : Nat → Nat) (inc : Inc f u) (k : Nat) (bound : Bounded k (u.map f)) :
    ∃ (v : Word) (p : Code), Enc u p ∧ Enc v p ∧ v.length = u.length ∧
      Bounded k v ∧ Good e v ∧ Same (u.map f) v ∧ v.head? = (u.map f).head? := by
  induction n generalizing u f k with
  | zero =>
    obtain rfl := eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    exact ⟨[],.nil,.nil,.nil,rfl,bound,good_iff.mpr
      ⟨good.1,fun _ _ _ _ _ h => by simp at h⟩,fun _ => Iff.rfl,rfl⟩
  | succ n ih =>
    cases u with
    | nil =>
      exact ⟨[],.nil,.nil,.nil,rfl,bound,good_iff.mpr
        ⟨good.1,fun _ _ _ _ _ h => by simp at h⟩,fun _ => Iff.rfl,rfl⟩
    | cons x u =>
      rw [length_cons] at size
      have s : u <+ x :: u := (Sublist.refl _).cons _
      have fx : f x < k := bound.1
      have rest : Bounded (k+1) (u.map f) := bound.2
      by_cases r : x ∈ u
      · obtain ⟨a,b,rfl,nx⟩ := first_gap r
        obtain ⟨ga,gb,lo,cross⟩ := decompose good nx
        obtain ⟨g,h,ig,jh,hx,down,m,low',sep⟩ := assign e lo (cross.apart lo)
          (by simp) (inc.restrict s.subset)
        simp only [length_append,length_cons] at size
        rw [map_append,bounded_append,length_map] at rest
        have ba : Bounded (k+1) (a.map g) :=
          bounded_all (fun i z => by have := low' i z; omega)
        have bb : Bounded (k+1+a.length) ((x::b).map h) := by
          apply bound_down rest.2
          exact fun i z => (down i z).imp_right (fun l => by omega)
        obtain ⟨c,p,ap,cp,lc,bc,gc,mc,_⟩ := ih a (by omega) ga g ig (k+1) ba
        obtain ⟨t,q,bq,tq,lt,bt,gt,mt,head⟩ :=
          ih (x::b) (by simp; omega) gb h jh (k+1+a.length) bb
        have l : Below (f x) c := fun i z => low' i ((mc i).mpr z)
        have z : Cross e (f x) c t :=
          fun i a j b => sep i ((mc i).mpr a) j ((mt j).mpr b)
        have eq : Same ((x::(a ++ x::b)).map f) (f x::(c ++ t)) :=
          same_cons _ (same_cat mc mt m)
        have rk := same_rank inc (by simp : x ∈ x::(a ++ x::b)) eq
        have sz : card a = card c := ig.card_map.symm.trans (card_same mc)
        cases t with
        | nil => simp at head
        | cons y v =>
          simp only [map_cons,head?_cons,hx,Option.some.injEq] at head
          subst y
          refine ⟨f x::(c ++ f x::v),_,.again nx ap bq,?_,?_,⟨fx,?_⟩,assemble gc gt l z,eq,rfl⟩
          · rw [rk,sz]
            exact .again l.out cp tq
          · simp only [length_cons,length_append] at lt ⊢
            omega
          · rw [bounded_append,lc]
            exact ⟨bc,bt⟩
      · obtain ⟨v,p,ep,ev,l,b,g,m,_⟩ := ih u (by omega) (good.sub s) f
          (inc.restrict s.subset) (k+1) rest
        have h : f x ∉ v := by
          intro t
          obtain ⟨i,mi,eq⟩ := mem_map.mp ((m _).mpr t)
          exact r ((inc.inj (mem_cons_of_mem _ mi) (by simp) eq) ▸ mi)
        have a : Same ((x::u).map f) (f x::v) := same_cons _ m
        refine ⟨f x::v,_,.once r ep,?_,by simp [l],⟨fx,b⟩,g.fresh h,a,rfl⟩
        rw [same_rank inc (by simp : x ∈ x::u) a]
        exact .once h ev

theorem compare (d e : Bool) (n : Nat) : count n (pattern d) ≤ count n (pattern e) := by
  apply by_relation n (fun u v => Good d u ∧ Same u v ∧ ∃ p, Enc u p ∧ Enc v p)
  · rintro u ⟨l,b,c,t⟩
    obtain ⟨v,p,ep,ev,s,bv,g,m,_⟩ := transport d e n u (by omega) ⟨c,t⟩ id
      (fun _ _ _ _ h => h) 1 (by simpa)
    exact ⟨v,⟨s.trans l,bv,g⟩,⟨c,t⟩,by simpa using m,p,ep,ev⟩
  · rintro u w v ⟨gu,s,p,a,b⟩ ⟨gw,t,q,c,h⟩
    exact a.recover gu c gw (fun z => (s z).trans (t z).symm) (b.unique h rfl)

end Wilf.Gap

namespace Wilf
def p2021 := Gap.pattern false
def p2120 := Gap.pattern true

theorem wilf2021 : Equivalent p2021 p2120 :=
  fun n => Nat.le_antisymm (Gap.compare _ _ n) (Gap.compare _ _ n)

#print axioms wilf2021
end Wilf

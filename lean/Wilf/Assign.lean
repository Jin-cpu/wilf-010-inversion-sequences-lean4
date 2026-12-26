import Wilf.Code

namespace Wilf.Gap
open List Tail
variable {x y i j : Nat} {a u v w : Word} {d : Bool} {f : Nat → Nat}

private theorem split_up (w : Word) (i j : Nat) (sz : card w = i+j) :
    ∃ l r : Word, l.Pairwise (· < ·) ∧ r.Pairwise (· < ·) ∧
      l.length = i ∧ r.length = j ∧ Same (l ++ r) w ∧
      ∀ x ∈ l, ∀ y ∈ r, x < y := by
  let t := keys w
  have k : t.length = i + j := sz
  have s : (t.take i ++ t.drop i).Pairwise (· < ·) := by
    rw [take_append_drop]
    exact sorted _
  obtain ⟨h,g,c⟩ := pairwise_append.mp s
  exact ⟨_,_,h,g,by simp [k],by simp [k],fun _ => by rw [take_append_drop]; exact mem_keys,c⟩

theorem split_keys (d : Bool) (w : Word) (i j : Nat) (sz : card w = i+j) :
    ∃ l r : Word, l.Pairwise (· < ·) ∧ r.Pairwise (· < ·) ∧
      l.length = i ∧ r.length = j ∧ Same (l ++ r) w ∧
      ∀ x ∈ l, ∀ y ∈ r, Tail.Ord d x y ∧ x ≠ y := by
  cases d
  · obtain ⟨r,l,g,h,b,a,m,c⟩ := split_up w j i (by omega)
    refine ⟨l,r,h,g,a,b,fun z => ?_,fun x u y v => ⟨Nat.le_of_lt (c y v x u),Nat.ne_of_gt (c y v x u)⟩⟩
    rw [← m z, mem_append,mem_append,or_comm]
  · obtain ⟨l,r,h,g,a,b,m,c⟩ := split_up w i j sz
    exact ⟨l,r,h,g,a,b,m,fun x u y v => ⟨Nat.le_of_lt (c x u y v),Nat.ne_of_lt (c x u y v)⟩⟩

theorem assign (d : Bool) (lo : Below x a) (dis : Apart a v) (mx : x ∈ v)
    (inc : Inc f (a ++ v)) :
    ∃ g h, Inc g a ∧ Inc h v ∧ h x = f x ∧ (∀ i ∈ v, h i = f i ∨ h i < f x) ∧
      Same (a.map g ++ v.map h) ((a ++ v).map f) ∧ Below (f x) (a.map g) ∧
      Cross d (f x) (a.map g) (v.map h) := by
  have fx := inc.restrict (v := v) (sublist_append_right _ _).subset
  have ax : low x a = a := filter_eq_self.mpr (fun i m => decide_eq_true (lo i m))
  have sz : card (low (f x) ((a ++ v).map f)) = card a + card (low x v) := by
    have e := inc.rank_map (mem_append.mpr (.inr mx))
    have eq : low x (a ++ v) = a ++ low x v := by
      simpa only [low,filter_append] using congrArg (· ++ low x v) ax
    unfold rank at e
    rw [e,eq,card_join (fun i m k => dis i m (mem_low.mp k).1)]
  obtain ⟨l,r,s,t,n,k,p,sep⟩ := split_keys d _ _ _ sz
  obtain ⟨g,ig,mg⟩ := rename_into a s n.symm
  obtain ⟨q,iq,mq⟩ := rename_into (low x v) t k.symm
  let h := fun i => if i < x then q i else f i
  have down : ∀ z ∈ l ++ r, z < f x := fun z m => (mem_low.mp ((p z).mp m)).2
  have qlo : ∀ i ∈ v, i < x → q i < f x := by
    intro i m e
    exact down (q i) (mem_append.mpr (.inr ((mq _).mp
      (mem_map.mpr ⟨i,mem_low.mpr ⟨m,e⟩,rfl⟩))))
  have incH : Inc h v := by
    intro i m j b lt
    by_cases ei : i < x
    · by_cases ej : j < x
      · simpa [h,ei,ej] using iq i (mem_low.mpr ⟨m,ei⟩) j (mem_low.mpr ⟨b,ej⟩) lt
      · have fj := (not_congr (fx.iff b mx)).mpr ej
        simp only [h,ite_eq_left ei,ite_eq_right ej]
        have := qlo _ m ei
        omega
    · have ej : ¬ j < x := by omega
      simpa [h,ei,ej] using fx i m j b lt
  have hm : ∀ z, z ∈ v.map h ↔ z ∈ r ∨ (z ∈ v.map f ∧ ¬ z < f x) := by
    intro z
    constructor
    · intro m
      obtain ⟨i,b,rfl⟩ := mem_map.mp m
      by_cases e : i < x
      · exact .inl ((mq _).mp (mem_map.mpr ⟨i,mem_low.mpr ⟨b,e⟩,by simp [h,e]⟩))
      · rw [show h i = f i by simp [h,e]]
        exact .inr ⟨mem_map.mpr ⟨i,b,rfl⟩,(not_congr (fx.iff b mx)).mpr e⟩
    · rintro (m | ⟨m,nz⟩)
      · obtain ⟨i,b,rfl⟩ := mem_map.mp ((mq _).mpr m)
        obtain ⟨a,e⟩ := mem_low.mp b
        exact mem_map.mpr ⟨i,a,by simp [h,e]⟩
      · obtain ⟨i,b,rfl⟩ := mem_map.mp m
        exact mem_map.mpr ⟨i,b,by simp [h,(not_congr (fx.iff b mx)).mp nz]⟩
  refine ⟨g,h,ig,incH,by simp [h],?_,?_,fun i m => down _ (mem_append.mpr (.inl ((mg i).mp m))),?_⟩
  · intro i m
    by_cases e : i < x
    · exact .inr (by simpa [h,e] using qlo i m e)
    · exact .inl (by simp [h,e])
  · intro z
    rw [mem_append,mg,hm,← or_assoc,← mem_append,p,mem_low]
    constructor
    · rintro (⟨m,_⟩ | ⟨m,_⟩)
      · exact m
      · rw [map_append]; exact mem_append.mpr (.inr m)
    · intro m
      by_cases e : z < f x
      · exact .inl ⟨m,e⟩
      · refine .inr ⟨?_,e⟩
        rw [map_append] at m
        apply (mem_append.mp m).resolve_left
        intro k
        obtain ⟨i,b,rfl⟩ := mem_map.mp k
        exact e (inc i (by simp [b]) x (by simp [mx]) (lo _ b))
  · intro i m j b lt
    exact sep i ((mg i).mp m) j (((hm j).mp b).resolve_right (fun k => k.2 lt))

end Wilf.Gap

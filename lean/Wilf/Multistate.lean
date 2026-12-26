import Wilf.Tally

/-! Multiplicities of ordered prefix choices for each mandatory suffix. -/
namespace Wilf.Occ
open Digits Census List

structure Stats (p : Quad) (w : Word) (a u v t : Nat) : Prop where
  done : a = occ p.pat w
  one : ∀ i < 10, digit u i = finish p.pat w [i]
  two : ∀ i < 10, ∀ j < 10, digit v (10*i+j) = finish p.pat w [i,j]
  three : ∀ i < 10, ∀ j < 10, ∀ k < 10, digit t (100*i+(10*j+k)) = finish p.pat w [i,j,k]

variable {p : Quad} {w : Word} {x a u v t b q i : Nat}

private theorem short (p : Quad) (s : Word) (l : s.length < 4) :
    finish p.pat [] s = 0 := by
  change indicator _ _ = _
  apply indicator_zero
  rintro ⟨_,_,_,_,e,_⟩
  have h := congrArg List.length e
  simp at h
  omega

theorem stats_empty (p : Quad) : Stats p [] 0 0 0 0 := by
  refine ⟨?_,fun _ _ => ?_,fun _ _ _ _ => ?_,fun _ _ _ _ _ _ => ?_⟩
  · rw [← finish_nil]
    exact (short _ _ (by decide)).symm
  all_goals rw [digit_zero,short _ _ (by simp)]

private theorem small (p : Quad) (w s : Word) (x : Nat) (len : w.length < 9) :
    finish p.pat w s + finish p.pat w (x::s) < 1024 := by
  rw [← finish_step]
  have l : (w ++ [x]).length ≤ 9 := by simp; omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (finish_bound _ _ _)
    (Nat.pow_le_pow_right (show 2 > 0 by decide) l)) (by decide)

theorem Stats.done_next (h : Stats p w a u v t) (m : x < 10) :
    put a u 10 x = occ p.pat (w ++ [x]) := by
  have get : readRow u 10 x = digit u x := by
    unfold readRow
    change (mask 10 &&& (u >>> (10*x))) = _
    rw [Nat.and_comm,show mask 10 = 2^10-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow,Nat.pow_mul]
    rfl
  unfold put
  rw [get,h.one _ m,h.done,← finish_nil,← finish_nil,finish_step]
  rfl

theorem Stats.next (h : Stats p w a u v t) (m : x < 10) (len : w.length < 9) :
    Stats p (w ++ [x]) (put a u 10 x) (put u v 100 x) (put v t 1000 x)
      (put t (packed p.test) 10000 x) := by
  refine ⟨h.done_next m,?_,?_,?_⟩
  · intro i hi
    have le : ∀ z < 10, digit u z + digit v (10*x+z) < 1024 := by
      intro z hz
      rw [h.one _ hz,h.two _ m _ hz]
      exact small _ _ [z] x len
    rw [digit_put u v 10 x i hi le,h.one _ hi,h.two _ m _ hi,finish_step]
  · intro i hi j hj
    have le : ∀ z < 100, digit v z + digit t (100*x+z) < 1024 := by
      intro z hz
      have l : z/10 < 10 := by omega
      have r : z%10 < 10 := by omega
      rw [show z = 10*(z/10)+z%10 by omega,h.two _ l _ r,h.three _ m _ l _ r]
      exact small _ _ [_,_] x len
    rw [digit_put v t 100 x (10*i+j) (by omega) le,h.two _ hi _ hj,
        h.three _ m _ hi _ hj,finish_step]
  · intro i hi j hj k hk
    have le : ∀ z < 1000, digit t z + digit (packed p.test) (1000*x+z) < 1024 := by
      intro z hz
      have l : z/100 < 10 := by omega
      have r : z%100/10 < 10 := by omega
      have b : z%100%10 < 10 := by omega
      rw [show z = 100*(z/100)+(10*(z%100/10)+z%100%10) by omega,h.three _ l _ r _ b,
        packed_spec _ m l r b,← full p w]
      exact small _ _ [_,_,_] x len
    rw [digit_put t (packed p.test) 1000 x _ (by omega) le,h.three _ hi _ hj _ hk,
      packed_spec _ m hi hj hk,← full p w,finish_step]

/-- Two binary masks suffice to enforce 010 alone. -/
structure Safe (w : Word) (b q : Nat) : Prop where
  ok : Clean w
  last : ∀ i < 12, b.testBit i = true ↔ ∃ j, [i,j] <+ w ∧ i < j
  pair : ∀ i < 12, ∀ j < 12, q.testBit (12*i+j) = true ↔ j ∈ w ∧ j < i

theorem safe_nil : Safe [] 0 0 := by
  exact ⟨fun _ _ _ h => by simp at h,by simp,by simp⟩

theorem Safe.valid (h : Safe w b q) (m : x < 12) :
    free b x = true ↔ Clean (w ++ [x]) := by
  rw [free_iff,h.last x m]
  constructor
  · intro n i j l t
    rcases (snoc_sublist (u := [i,j]) (x := i)).mp t with s|⟨rfl,s⟩
    · exact h.ok _ _ l s
    · exact n ⟨j,s,l⟩
  · rintro c ⟨j,t,l⟩
    exact c x j l (t.append (.refl [x]))

theorem Safe.next (h : Safe w b q) (m : x < 12) (e : free b x = true) :
    Safe (w ++ [x]) (update b q 12 x) (update q initial 144 x) := by
  refine ⟨(h.valid m).mp e,?_,?_⟩
  · intro i l
    rw [test_update _ _ _ _ l,Bool.or_eq_true,h.last _ l,h.pair _ m _ l]
    constructor
    · rintro (⟨j,t,k⟩|⟨z,k⟩)
      · exact ⟨j,sublist_append_of_sublist_left t,k⟩
      · exact ⟨x,(singleton_sublist.mpr z).append (.refl [x]),k⟩
    · rintro ⟨j,s,k⟩
      rcases (snoc_sublist (u := [i]) (x := j)).mp s with t|⟨rfl,t⟩
      · exact .inl ⟨j,t,k⟩
      · exact .inr ⟨singleton_sublist.mp t,k⟩
  · intro i l j r
    rw [test_update _ _ _ _ (by omega),Bool.or_eq_true,h.pair _ l _ r,
      initial,test_cube _ m l r]
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,mem_append,mem_singleton]
    change (j ∈ w ∧ j < i ∨ x = j ∧ x+1 ≤ i) ↔ (j ∈ w ∨ j = x) ∧ j < i
    by_cases a : j ∈ w <;> simp [a] <;> omega

end Wilf.Occ

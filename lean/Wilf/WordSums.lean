import Wilf.PowerClass

/-! Interpret the moment tests directly as sums over clean inversion sequences. -/
namespace Wilf.Occ
open List Moments

private theorem linear (p : Quad) (f g h : Nat → Nat) (c : Nat)
    (e : ∀ i, f i = c * g i + h i) :
    reward p f [] 1 10 = c * reward p g [] 1 10 + reward p h [] 1 10 := by
  classical
  let term := fun (u : Nat → Nat) (w : Word) => if Clean w then u (occ p.pat w) else 0
  have eq : ∀ w, term f w = c * term g w + term h w := by
    intro w
    by_cases b : Clean w <;> simp [term,b,e]
  change ((allWords 1 10).map (term f)).sum =
    c * ((allWords 1 10).map (term g)).sum + ((allWords 1 10).map (term h)).sum
  induction allWords 1 10 with
  | nil => simp
  | cons w xs ih =>
    simp only [map_cons,sum_cons,eq,ih,Nat.mul_add]
    omega

def window (r j n i : Nat) := if j ≤ i ∧ i < j+n then i^r else 0

theorem window_eq (p : Quad) (r j n : Nat) :
    reward p (window r j n) [] 1 10 =
      terms r j (fun i => dist p.pat 10 (j+i)) n := by
  induction n generalizing j with
  | zero =>
    classical
    change ((allWords 1 10).map (fun w =>
      if Clean w then window r j 0 (occ p.pat w) else 0)).sum = 0
    have f : ∀ i, window r j 0 i = 0 := by intro i; simp [window]; omega
    induction allWords 1 10 <;> simp_all
  | succ n ih =>
    have e : ∀ i, window r j (n+1) i = j^r * hit j i + window r (j+1) n i := by
      intro i
      simp only [window,hit,Nat.beq_eq,Bool.cond_eq_ite]
      by_cases h : i = j
      · subst i; simp; omega
      · simp only [h,ite_false,Nat.mul_zero,Nat.zero_add]
        split <;> split <;> omega
    rw [linear _ _ _ _ _ e,reward_hit,ih,terms,Nat.add_zero]
    have eq : (fun i => dist p.pat 10 (j+1+i)) = (fun i => dist p.pat 10 (j+(i+1))) := by
      funext i
      rw [show j+1+i = j+(i+1) by omega]
    rw [eq]
    simp only [Nat.add_zero]

theorem occur_le {w : Word} (p : Quad) (m : w ∈ allWords 1 10) (c : Clean w) :
    occ p.pat w ≤ 210 := by
  apply Nat.le_of_not_lt
  intro h
  have t := Polys.no_larger p _ h
  have e : bucket p.pat 10 (occ p.pat w) = [] := length_eq_zero_iff.mp t
  have k := allWords_iff.mp m
  have z : w ∈ bucket p.pat 10 (occ p.pat w) := mem_bucket.mpr ⟨k.1,k.2,c,rfl⟩
  rw [e] at z
  contradiction

end Wilf.Occ

namespace Wilf.Quad
open List Occ Moments

theorem powerSum_words (p : Quad) (r : Nat) (h : 0 < r) :
    p.powerSum r = reward p (fun i => i ^ r) [] 1 10 := by
  classical
  have eq : (fun i => p.N 10 (i+1)) = (fun i => dist p.pat 10 (1+i)) := by
    funext i
    rw [N,Nat.add_comm i 1]
  rw [powerSum,eq,← window_eq]
  change ((allWords 1 10).map (fun w =>
    if Clean w then window r 1 210 (occ p.pat w) else 0)).sum =
    ((allWords 1 10).map (fun w => if Clean w then (occ p.pat w)^r else 0)).sum
  apply congrArg List.sum
  apply map_congr_left
  intro w m
  by_cases c : Clean w
  · have b := occur_le p m c
    by_cases a : occ p.pat w = 0
    · simp [c,a,window,Nat.zero_pow h]
    · simp [c,window,show 1 ≤ occ p.pat w by omega,show occ p.pat w < 1+210 by omega]
  · simp [c]

theorem orderedPairs_words (p : Quad) :
    p.orderedPairs = reward p (fun i => i * (i-1)) [] 1 10 := by
  have t : ∀ i : Nat, i^2 = 1 * (i^1) + i * (i-1) := by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.pow_succ, Nat.pow_one, Nat.mul_succ (i+1) i]
      simp [Nat.add_comm]
  have z := Occ.linear p (fun i => i^2) (fun i => i^1) (fun i => i * (i-1)) 1 t
  rw [orderedPairs,powerSum_words p 2 (by decide),powerSum_words p 1 (by decide),z,Nat.one_mul,
      Nat.add_sub_cancel_left]

theorem words_criterion (r : Nat) (h : 2 ≤ r) (p q : Quad) : p.StrongEq q ↔
    reward p (fun k => k^r) [] 1 10 = reward q (fun k => k^r) [] 1 10 := by
  rw [power_criterion r h,powerSum_words _ _ (by omega),powerSum_words _ _ (by omega)]

#print axioms words_criterion
#print axioms orderedPairs_words
end Wilf.Quad

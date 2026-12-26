import Wilf.Quick

/-! A single kernel computation at B = 10^7 recovers every coefficient.
The bound on the number of words is independent of the occurrence pattern. -/
namespace Wilf.Occ
open List

def power (i : Nat) := Nat.pow 10000000 i

def shiftPower (j i : Nat) := if i < j then 0 else power (i-j)

private theorem shift_step (j i : Nat) :
    shiftPower j i = hit j i + 10000000 * shiftPower (j+1) i := by
  simp only [shiftPower,hit,Bool.cond_eq_ite,Nat.beq_eq]
  by_cases a : i < j
  · simp [a,show i < j+1 by omega,show i ≠ j by omega]
  by_cases b : i = j
  · subst i
    simp [power]
  simp only [a,b,show ¬i < j+1 by omega,ite_false,Nat.zero_add,power]
  change (10000000 : Nat)^(i-j) = 10000000 * (10000000 : Nat)^(i-(j+1))
  rw [show i-j = (i-(j+1))+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem reward_linear (p : Quad) (n : Nat) (f g h : Nat → Nat)
    (e : ∀ i, f i = g i + 10000000 * h i) :
    reward p f [] 1 n = reward p g [] 1 n + 10000000 * reward p h [] 1 n := by
  classical
  let term := fun (u : Nat → Nat) (w : Word) => if Clean w then u (occ p.pat w) else 0
  have eq : ∀ w, term f w = term g w + 10000000 * term h w := by
    intro w
    by_cases c : Clean w <;> simp [term,c,e]
  change ((allWords 1 n).map (term f)).sum =
    ((allWords 1 n).map (term g)).sum + 10000000 * ((allWords 1 n).map (term h)).sum
  induction allWords 1 n with
  | nil => simp
  | cons w xs ih =>
    simp only [map_cons,sum_cons,eq,ih,Nat.mul_add]
    omega

def digit : Nat → Nat → Nat
  | z,0 => z % 10000000
  | z,k+1 => digit (z / 10000000) k

private theorem digit_dist (p : Quad) (k j : Nat) :
    digit (reward p (shiftPower j) [] 1 10) k = dist p.pat 10 (j+k) := by
  induction k generalizing j with
  | zero =>
    rw [digit,reward_linear p 10 _ _ _ (shift_step j),reward_hit,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (dist_lt _ _),Nat.add_zero]
  | succ k ih =>
    rw [digit,reward_linear p 10 _ _ _ (shift_step j),reward_hit,Nat.add_comm,
        Nat.mul_add_div (by decide),Nat.div_eq_of_lt (dist_lt _ _),Nat.add_zero,
        ih,show j+1+k = j+(k+1) by omega]

theorem digit_correct (p : Quad) (k : Nat) :
    digit (tally p power 10) k = dist p.pat 10 k := by
  have e : power = shiftPower 0 := by funext i; simp [shiftPower]
  rw [tally_correct _ _ (Nat.le_refl 10),e,digit_dist,Nat.zero_add]

def baseValue : List Nat → Nat
  | [] => 0
  | a::l => a + 10000000 * baseValue l

def coeff : List Nat → Nat → Nat
  | [],_ => 0
  | a::_,0 => a
  | _::l,k+1 => coeff l k

def small (l : List Nat) := l.all (fun i => i < 10000000)

theorem digit_list {l : List Nat} (b : small l = true) (k : Nat) :
    digit (baseValue l) k = coeff l k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [small,all_cons,Bool.and_eq_true,decide_eq_true_eq] at b
      rw [digit,baseValue,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.1,coeff]
  | succ k ih =>
    cases l with
    | nil =>
      have f := ih (l := []) rfl
      simpa only [digit,baseValue,Nat.zero_div,coeff] using f
    | cons a l =>
      simp only [small,all_cons,Bool.and_eq_true,decide_eq_true_eq] at b
      rw [digit,baseValue,Nat.add_comm,Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt b.1,Nat.add_zero,ih b.2,coeff]

theorem coeff_zero {l : List Nat} {k : Nat} (bound : l.length ≤ k) :
    coeff l k = 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    cases k with
    | zero => simp at bound
    | succ k => exact ih (by simpa using bound)

def Correct (p : Quad) (l : List Nat) : Prop := ∀ k, dist p.pat 10 k = coeff l k

theorem correct_of_fast (p : Quad) (l : List Nat) (z : Nat)
    (a : quick power (Digits.packed p.test) 9 1 0 0 0 0 0 0 = z)
    (b : z = baseValue l) (c : small l = true) : Correct p l := by
  intro k
  have e := (fast_tally p power 9).symm.trans (a.trans b)
  exact (digit_correct p k).symm.trans
    ((congrArg (fun t => digit t k) e).trans (digit_list c k))

theorem Correct.duo_eq {p : Quad} {l : List Nat} (h : Correct p l) :
    duo p = (coeff l 1,coeff l 2) := by rw [duo_correct,h 1,h 2]

#print axioms correct_of_fast
end Wilf.Occ

import Init

/-! Integer moments of finite nonnegative measures on the positive integers.
An order on all weighted tails propagates from an exponent to its successor. -/
namespace Wilf.Moments
open List

/-- The list begins at index j. Missing trailing entries are zero. -/
def wt (r j : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => j ^ r * a + wt r (j+1) l

/-- Every suffix of the left list has no greater weighted mass.
The check below also requires the right list to be at least as long. -/
def tails (r j : Nat) : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | a::l,b::u =>
    decide (wt r j (a::l) ≤ wt r j (b::u)) && tails r (j+1) l u

variable {r j : Nat} {l u : List Nat}

private theorem both {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

theorem initial (h : tails r j l u = true) : wt r j l ≤ wt r j u := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l =>
    cases u with
    | nil => cases h
    | cons b u => exact of_decide_eq_true (both.mp h).1

theorem up (r j a : Nat) (l : List Nat) :
    wt (r+1) j (a::l) = j * (j ^ r * a) + wt (r+1) (j+1) l := by
  rw [wt,Nat.pow_succ,Nat.mul_comm _ j,Nat.mul_assoc]

private theorem base_le (r j : Nat) (u : List Nat) : j * wt r j u ≤ wt (r+1) j u := by
  induction u generalizing j with
  | nil => simp [wt]
  | cons b u ih =>
    have h := ih (j+1)
    rw [Nat.succ_mul] at h
    rw [up,wt,Nat.mul_add]
    omega

/-- Nonnegative weighted-tail differences at exponent r stay nonnegative at
r+1. The difference of the first tails is multiplied by at least j. -/
theorem improve (h : tails r j l u = true) :
    tails (r+1) j l u = true ∧
      wt (r+1) j l + j * wt r j u ≤ wt (r+1) j u + j * wt r j l := by
  induction l generalizing u j with
  | nil =>
    exact ⟨rfl,by simpa only [wt,Nat.zero_add,Nat.mul_zero,Nat.add_zero] using base_le r j u⟩
  | cons a l ih =>
    cases u with
    | nil => cases h
    | cons b u =>
      have m := initial h
      have x : tails r (j+1) l u = true := (both.mp h).2
      have y := initial x
      obtain ⟨recStep,est⟩ := ih x
      rw [Nat.succ_mul,Nat.succ_mul] at est
      have bound : wt (r+1) j (a::l) + j * wt r j (b::u) ≤
          wt (r+1) j (b::u) + j * wt r j (a::l) := by
        rw [up,up]
        simp only [wt,Nat.mul_add]
        omega
      have le := Nat.mul_le_mul_left j m
      have v : wt (r+1) j (a::l) ≤ wt (r+1) j (b::u) := by omega
      exact ⟨both.mpr ⟨decide_eq_true v,recStep⟩,bound⟩

def moment (r : Nat) (a : List Nat) := wt r 1 a.tail

def ordered (r : Nat) (a b : List Nat) :=
  decide (moment r a < moment r b) && tails r 1 a.tail b.tail

theorem upgrade {a b : List Nat} (h : ordered r a b = true) : ordered (r+1) a b = true := by
  have q := both.mp h
  have lt : wt r 1 a.tail < wt r 1 b.tail := of_decide_eq_true q.1
  obtain ⟨i,z⟩ := improve q.2
  rw [Nat.one_mul,Nat.one_mul] at z
  exact both.mpr ⟨decide_eq_true (show wt (r+1) 1 a.tail < wt (r+1) 1 b.tail by omega),i⟩

theorem forever {a b : List Nat} (h : ordered r a b = true) (v : Nat) (e : r ≤ v) :
    moment v a < moment v b := by
  have z : ordered v a b = true := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    clear e
    induction k with
    | zero => exact h
    | succ k ih => exact upgrade ih
  exact of_decide_eq_true (both.mp z).1

def chain (r : Nat) : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | a::b::l => ordered r a b && chain r (b::l)

theorem forever_list {a : List (List Nat)} (h : chain r a = true) (v : Nat) (e : r ≤ v) :
    (a.map (moment v)).Pairwise (· < ·) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have m := both.mp h
      have s := forever m.1 v e
      have z := ih m.2
      rw [map_cons,pairwise_cons]
      refine ⟨?_,z⟩
      rw [map_cons,pairwise_cons] at z
      rw [map_cons]
      intro w hw
      rcases mem_cons.mp hw with rfl|q
      · exact s
      · exact Nat.lt_trans s (z.1 _ q)

theorem nodup_forever {a : List (List Nat)} (h : chain r a = true) (v : Nat) (e : r ≤ v) :
    (a.map (moment v)).Nodup :=
  (forever_list h v e).imp (fun t => Nat.ne_of_lt t)

#print axioms nodup_forever
end Wilf.Moments

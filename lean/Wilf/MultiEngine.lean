import Wilf.Multistate

namespace Wilf.Occ
open List Census Digits

def run (score : Nat → Nat) (r n : Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (fun k b _ a u _ _ =>
      addUp k fun x => bif free b x then score (put a u 10 x) else 0)
    (fun _ step k b q a u v t =>
      addUp k (fun x =>
        bif free b x then
          force (update b q 12 x) fun nb =>
          force (update q initial 144 x) fun nq =>
          force (put a u 10 x) fun na =>
          force (put u v 100 x) fun nu =>
          force (put v t 1000 x) fun nv =>
          force (put t r 10000 x) fun nt =>
          step (Nat.add k 1) nb nq na nu nv nt
        else 0)) n

theorem run_step (score : Nat → Nat) (r n k b q a u v t : Nat) :
    run score r (n+1) k b q a u v t =
      addUp k (fun x =>
        bif free b x then
          run score r n (k+1) (update b q 12 x) (update q initial 144 x)
          (put a u 10 x) (put u v 100 x) (put v t 1000 x) (put t r 10000 x)
        else 0) := rfl

def tally (p : Quad) (score : Nat → Nat) : Nat → Nat
  | 0 => score 0
  | n+1 => run score (packed p.test) n 1 0 0 0 0 0 0

theorem run_correct {p : Quad} {w : Word} {k n b q a u v t : Nat} (score : Nat → Nat)
    (g : Safe w b q) (s : Stats p w a u v t) (l : w.length + 1 = k) (bound : k+n ≤ 10) :
    run score (packed p.test) n k b q a u v t = reward p score w k (n+1) := by
  induction n generalizing w k b q a u v t with
  | zero =>
    rw [reward_step]
    change addUp k (fun x => bif free b x then score (put a u 10 x) else 0) = _
    apply addUp_congr
    intro x hx
    have m : x < 12 := by omega
    cases e : free b x
    · exact (reward_bad (fun h => Bool.eq_false_iff.mp e ((g.valid m).mpr h)) _ _ _ _).symm
    · exact (congrArg score (s.done_next (by omega))).trans
        (reward_base ((g.valid m).mp e) _ _ _).symm
  | succ n ih =>
    rw [run_step,reward_step]
    apply addUp_congr
    intro x hx
    have m : x < 12 := by omega
    cases e : free b x
    · exact (reward_bad (fun h => Bool.eq_false_iff.mp e ((g.valid m).mpr h)) _ _ _ _).symm
    · exact ih (g.next m e) (s.next (by omega) (by omega)) (by simp [l]) (by omega)

theorem tally_correct (p : Quad) (score : Nat → Nat) {n : Nat} (h : n ≤ 10) :
    tally p score n = reward p score [] 1 n := by
  cases n with
  | zero =>
    rw [reward_base safe_nil.ok,tally,← (stats_empty p).done]
  | succ n => exact run_correct score safe_nil (stats_empty p) rfl (by omega)

theorem tally_hit (p : Quad) {n : Nat} (h : n ≤ 10) (k : Nat) :
    tally p (hit k) n = dist p.pat n k :=
  (tally_correct _ _ h).trans (reward_hit _ _ _)

/-- Two independently recoverable counts from one run. -/
def duo (p : Quad) : Nat × Nat :=
  let z := tally p grade 10
  (z % 10000000,z / 10000000)

theorem duo_correct (p : Quad) :
    duo p = (dist p.pat 10 1,dist p.pat 10 2) := by
  have l := dist_lt p.pat 1
  simp only [duo,tally_correct p grade (Nat.le_refl 10),reward_grade]
  have h := Nat.div_eq_of_lt l
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_comm,
    Nat.mul_add_div (by decide),h,Nat.add_zero]

#print axioms duo_correct
end Wilf.Occ

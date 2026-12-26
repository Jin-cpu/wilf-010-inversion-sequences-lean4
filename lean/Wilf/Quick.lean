import Wilf.MultiEngine

namespace Wilf.Occ
open List Census Digits

/-- If there are fewer than j free positions, a j-letter suffix counter is
never read. Discard it before forcing any arithmetic on the corresponding row. -/
def quick (score : Nat → Nat) (r n : Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (fun k b _ a u _ _ =>
      addUp k fun x => bif free b x then score (put a u 10 x) else 0)
    (fun i step k b q a u v t =>
      addUp k (fun x =>
        bif free b x then
          force (update b q 12 x) fun nb =>
          force (put a u 10 x) fun na =>
          force (put u v 100 x) fun nu =>
          bif Nat.beq i 0 then step (Nat.add k 1) nb 0 na nu 0 0 else
          force (update q initial 144 x) fun nq =>
          force (put v t 1000 x) fun nv =>
          bif Nat.beq i 1 then step (Nat.add k 1) nb nq na nu nv 0 else
          force (put t r 10000 x) fun nt =>
          step (Nat.add k 1) nb nq na nu nv nt
        else 0)) n

theorem quick_eq (score : Nat → Nat) (r n : Nat) : quick score r n = run score r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k b q a u v t
    change addUp k (fun x =>
        bif free b x then
          force (update b q 12 x) fun nb =>
          force (put a u 10 x) fun na =>
          force (put u v 100 x) fun nu =>
          bif Nat.beq n 0 then quick score r n (Nat.add k 1) nb 0 na nu 0 0 else
          force (update q initial 144 x) fun nq =>
          force (put v t 1000 x) fun nv =>
          bif Nat.beq n 1 then quick score r n (Nat.add k 1) nb nq na nu nv 0 else
          force (put t r 10000 x) fun nt =>
          quick score r n (Nat.add k 1) nb nq na nu nv nt
        else 0) = _
    rw [ih,run_step]
    apply addUp_congr
    intro x _
    simp only [force_eq]
    cases n with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ j => rfl


theorem fast_tally (p : Quad) (score : Nat → Nat) (n : Nat) :
    quick score (packed p.test) n 1 0 0 0 0 0 0 = tally p score (n+1) :=
  congrArg (fun g => g 1 0 0 0 0 0 0) (quick_eq score (packed p.test) n)

theorem duo_of_quick (p : Quad) (a b z : Nat)
    (h : quick grade (packed p.test) 9 1 0 0 0 0 0 0 = z)
    (e : (z % 10000000,z / 10000000) = (a,b)) : duo p = (a,b) :=
  (congrArg (fun i => (i % 10000000,i / 10000000))
    ((fast_tally p grade 9).symm.trans h)).trans e

end Wilf.Occ

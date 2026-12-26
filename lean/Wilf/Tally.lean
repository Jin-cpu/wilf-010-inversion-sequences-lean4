import Wilf.Strong
import Wilf.Digits

/-! A weighted sum over all clean extensions of a prefix. -/
namespace Wilf.Occ
open List Census

private def total (a : List Word) (g : Word → Nat) := (a.map g).sum

open scoped Classical in
noncomputable def reward (p : Quad) (score : Nat → Nat) (w : Word) (k n : Nat) :=
  total (allWords k n) fun v => if Clean (w ++ v) then score (occ p.pat (w ++ v)) else 0

variable {p : Quad} {w : Word} {n k : Nat}

private theorem total_flat (k : Nat) (l : List Word) (g : Word → Nat) :
    total ((range k).flatMap fun x => l.map (x::·)) g =
      addUp k (fun x => total l (fun v => g (x::v))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold total at *
    rw [range_succ,flatMap_append,map_append,sum_append,ih,addUp_succ]
    simp [Function.comp_def]

theorem reward_step (p : Quad) (score : Nat → Nat) (w : Word) (k n : Nat) :
    reward p score w k (n+1) = addUp k (fun x => reward p score (w ++ [x]) (k+1) n) := by
  classical
  rw [reward,allWords,total_flat]
  apply addUp_congr
  intro i _
  simp only [reward,append_assoc,singleton_append]

theorem reward_bad (bad : ¬ Clean w) (p : Quad) (score : Nat → Nat) (k n : Nat) :
    reward p score w k n = 0 := by
  classical
  have f : ∀ v : Word, ¬ Clean (w ++ v) :=
    fun v h => bad (h.sub (sublist_append_left w v))
  unfold reward total
  induction allWords k n <;> simp_all

theorem reward_base (h : Clean w) (p : Quad) (score : Nat → Nat) (k : Nat) :
    reward p score w k 0 = score (occ p.pat w) := by
  simp [reward,total,allWords,h]

def hit (k i : Nat) := bif Nat.beq i k then 1 else 0
def grade (i : Nat) := bif Nat.beq i 1 then 1 else bif Nat.beq i 2 then 10000000 else 0

theorem reward_hit (p : Quad) (n k : Nat) : reward p (hit k) [] 1 n = dist p.pat n k := by
  classical
  unfold reward total dist bucket
  induction allWords 1 n with
  | nil => rfl
  | cons a l ih =>
    rw [map_cons,sum_cons,filter_cons,ih]
    by_cases c : Clean a <;> by_cases t : occ p.pat a = k <;>
      simp [c,t,hit,Nat.beq_eq,Bool.cond_eq_ite,Nat.add_comm]

theorem reward_grade (p : Quad) (n : Nat) : reward p grade [] 1 n =
    dist p.pat n 1 + 10000000 * dist p.pat n 2 := by
  classical
  rw [← reward_hit,← reward_hit]
  unfold reward total
  induction allWords 1 n with
  | nil => rfl
  | cons a l ih =>
    simp only [map_cons,sum_cons]
    rw [ih]
    simp only [nil_append]
    by_cases c : Clean a
    · simp only [c,ite_true,grade,hit,Bool.cond_eq_ite,Nat.beq_eq]
      split <;> split <;> omega
    · simp [c]

/-- Bound the number of words before restricting to clean ones. -/
private theorem size_words (k n : Nat) :
    (allWords k n).length = Nat.rec (motive := fun _ => Nat → Nat)
      (fun _ => 1) (fun _ g j => j * g (j+1)) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [allWords]
    have h : ∀ (s : Word) (l : List Word),
        (s.flatMap (fun i => l.map (i::·))).length = s.length * l.length := by
      intro s l
      induction s with
      | nil => simp
      | cons i u t => simp [t,Nat.succ_mul,Nat.add_comm]
    rw [h,length_range,ih]

theorem dist_lt (p : Property) (k : Nat) : dist p 10 k < 10000000 := by
  have h : (allWords 1 10).length < 10000000 := by rw [size_words]; decide +kernel
  exact Nat.lt_of_le_of_lt (length_filter_le _ _) h

end Wilf.Occ

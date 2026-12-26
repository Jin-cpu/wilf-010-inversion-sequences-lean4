import Wilf.Difference
namespace Wilf.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def sweep (f : Nat → Bool) (n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && f i) n

theorem sweep_spec {f : Nat → Bool} {n : Nat} :
    sweep f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i l => (Nat.not_lt_zero i l).elim,fun _ => rfl⟩
  | succ n ih =>
    change (sweep f n && f n) = true ↔ _
    rw [Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,g⟩ i hi => if e : i = n then e.symm ▸ g else h _ (by omega),
      fun h => ⟨fun i l => h _ (by omega),h n (by omega)⟩⟩

theorem agree11 (n : Nat) (h : n < 12) :
    (⟨3,0,1,2⟩ : Quad).A n = (⟨3,2,0,1⟩ : Quad).A n := by
  have chk : sweep (fun i =>
      Nat.beq ((⟨3,0,1,2⟩ : Quad).eval i) ((⟨3,2,0,1⟩ : Quad).eval i)) 12 = true := by
    decide +kernel
  rw [eval_eq _ (by omega),eval_eq _ (by omega)]
  exact Nat.beq_eq.mp (sweep_spec.mp chk n h)

theorem first_difference (n : Nat) (hn : n ≤ 12) :
    (⟨3,0,1,2⟩ : Quad).A n = (⟨3,2,0,1⟩ : Quad).A n ↔ n < 12 := by
  refine ⟨fun h => ?_,agree11 n⟩
  by_cases e : n = 12
  · subst n
    rw [a3012,a3201] at h
    contradiction
  · omega

#print axioms first_difference
end Wilf.Quad

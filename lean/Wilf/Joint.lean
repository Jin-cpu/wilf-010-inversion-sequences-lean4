import Wilf.Minimum

/-! The four disjoint cells underlying the minimal counterexample. -/
namespace Wilf.Joint
open List Census Quad

open scoped Classical in
noncomputable def mass (xs : List Word) (s : Property) :=
  (xs.filter fun w => decide (Clean w ∧ s w)).length

theorem mass_rule (p : Test) (n : Nat) : count n (Four (asRule p)) =
    mass (allWords 1 n) (Avoid (Four (asRule p))) := by
  classical
  rw [count_eq,ways,pool,mass]
  apply congrArg List.length
  apply filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  exact Iff.trans (iff_of_eq (@decide_eq_true_eq _ _)) (Iff.symm (iff_of_eq (@decide_eq_true_eq _ _)))

theorem split (s t : Property) (xs : List Word) :
    mass xs s = mass xs (fun w => s w ∧ t w) + mass xs (fun w => s w ∧ ¬ t w) := by
  classical
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    by_cases h : Clean w <;> by_cases a : s w <;> by_cases b : t w <;>
      simp [mass,h,a,b] at ih ⊢ <;> omega

theorem mass_congr (xs : List Word) {s t : Property} (h : ∀ w, s w ↔ t w) :
    mass xs s = mass xs t :=
  congrArg _ (funext fun w => propext (h w))

def union (p q : Quad) : Test := fun a b c d => p.test a b c d || q.test a b c d
def emptyTest : Test := fun _ _ _ _ => false

theorem neither (p q : Quad) (w : Word) :
    Avoid (Four (asRule (union p q))) w ↔ Avoid p.pat w ∧ Avoid q.pat w := by
  simp only [pat,avoid_four,asRule,union,Bool.or_eq_true]
  constructor
  · exact fun h => ⟨fun a b c d e => h a b c d (.inl e),fun a b c d e => h a b c d (.inr e)⟩
  · rintro ⟨h,k⟩ a b c d (e|e)
    · exact h _ _ _ _ e
    · exact k _ _ _ _ e

theorem empty_rule (w : Word) : Avoid (Four (asRule emptyTest)) w := by
  simp [avoid_four,asRule,emptyTest]

/-- In order, neither occurs, p only, q only, and both occur. -/
abbrev Cells := Nat × Nat × Nat × Nat

noncomputable def cells (p q : Quad) (n : Nat) : Cells :=
  let x := allWords 1 n
  let s := Avoid p.pat
  let t := Avoid q.pat
  (mass x (fun w => s w ∧ t w),mass x (fun w => ¬ s w ∧ t w),
   mass x (fun w => s w ∧ ¬ t w),mass x (fun w => ¬ s w ∧ ¬ t w))

def compute (p q : Quad) (n : Nat) : Cells :=
  let a := p.eval n
  let b := q.eval n
  let c := fast (union p q) n
  let total := fast emptyTest n
  (c,b-c,a-c,total+c-(a+b))

private theorem add_eq {a b c d : Nat} (f : a = b) (g : c = d) : a+c = b+d := by
  rw [f,g]

theorem cells_eq (p q : Quad) {n : Nat} (h : n ≤ 12) : cells p q n = compute p q n := by
  classical
  let xs := allWords 1 n
  let s := Avoid p.pat
  let t := Avoid q.pat
  have a : p.eval n = mass xs s := (fast_correct p.test h).symm.trans (mass_rule p.test _)
  have b : q.eval n = mass xs t := (fast_correct q.test h).symm.trans (mass_rule q.test _)
  have c : fast (union p q) n = mass xs (fun w => s w ∧ t w) :=
    (fast_correct _ h).symm.trans ((mass_rule _ _).trans (mass_congr xs (neither p q)))
  have d : fast emptyTest n = mass xs s + mass xs (fun w => ¬ s w) := by
    rw [← fast_correct _ h,mass_rule,split _ s]
    exact add_eq (mass_congr _ fun w => and_iff_right (empty_rule w))
      (mass_congr _ fun w => and_iff_right (empty_rule w))
  have f : mass xs t = mass xs (fun w => s w ∧ t w) + mass xs (fun w => ¬ s w ∧ t w) :=
    (split t s xs).trans (add_eq (mass_congr _ fun _ => and_comm)
      (mass_congr _ fun _ => and_comm))
  have g := split s t xs
  have k := split (fun w => ¬ s w) t xs
  unfold compute
  simp only [a,b,c,d]
  change (mass xs (fun w => s w ∧ t w),mass xs (fun w => ¬ s w ∧ t w),
    mass xs (fun w => s w ∧ ¬ t w),mass xs (fun w => ¬ s w ∧ ¬ t w)) = _
  simp only [Prod.mk.injEq]
  exact ⟨trivial,by omega,by omega,by omega⟩

end Wilf.Joint

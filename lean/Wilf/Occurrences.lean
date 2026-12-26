import Wilf.Patterns

/-! Ordinary subsequences counted with their full multiplicity.
At each position we either skip the letter or take it. -/
namespace Wilf.Occ
open List

def weight (f : Word → Nat) : Word → Nat
  | [] => f []
  | x::w => weight f w + weight (fun v => f (x::v)) w

variable {w u v a b : Word} {f g : Word → Nat} {p q : Property} {x k : Nat}

theorem weight_congr (h : ∀ s, s <+ w → f s = g s) : weight f w = weight g w := by
  induction w generalizing f g with
  | nil => exact h [] (.refl _)
  | cons x w ih =>
    rw [weight,weight]
    exact congr (congrArg Nat.add (ih fun s m => h _ (m.cons _)))
      (ih fun s m => h _ (m.cons_cons _))

theorem weight_plus (f g : Word → Nat) (w : Word) :
    weight (fun v => f v + g v) w = weight f w + weight g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons x w ih =>
    simp only [weight,ih]
    omega

theorem weight_bound (w : Word) (h : ∀ v, f v ≤ 1) : weight f w ≤ 2 ^ w.length := by
  induction w generalizing f with
  | nil => exact h _
  | cons x w ih =>
    rw [weight,length_cons,Nat.pow_succ]
    have a := ih h
    have b := ih (f := fun u => f (x::u)) (fun u => h _)
    omega

theorem weight_zero : weight f w = 0 ↔ ∀ v, v <+ w → f v = 0 := by
  induction w generalizing f with
  | nil =>
    exact ⟨fun h v s => by obtain rfl := sublist_nil.mp s; exact h,fun h => h _ (.refl _)⟩
  | cons x w ih =>
    rw [weight,Nat.add_eq_zero_iff,ih,ih]
    constructor
    · rintro ⟨l,r⟩ v s
      rcases sublist_cons_iff.mp s with t|⟨u,rfl,t⟩
      · exact l v t
      · exact r u t
    · exact fun h => ⟨fun v t => h _ (t.cons x),fun v t => h _ (t.cons_cons x)⟩

theorem empty_weight (c : Nat) (w : Word) :
    weight (fun v => if v = [] then c else 0) w = c := by
  induction w with
  | nil => simp [weight]
  | cons x w ih =>
    rw [weight,ih]
    have e : weight (fun v : Word => if x::v = [] then c else 0) w = 0 :=
      weight_zero.mpr (by simp)
    rw [e,Nat.add_zero]

theorem weight_append (f : Word → Nat) (a b : Word) :
    weight f (a ++ b) = weight (fun u => weight (fun v => f (u ++ v)) b) a := by
  induction a generalizing f with
  | nil => rfl
  | cons x a ih =>
    rw [cons_append,weight,weight,ih,ih]
    rfl

theorem weight_snoc (f : Word → Nat) (w : Word) (x : Nat) :
    weight f (w ++ [x]) = weight f w + weight (fun v => f (v ++ [x])) w := by
  rw [weight_append]
  simp only [weight,append_nil,weight_plus]

theorem weight_reverse (f : Word → Nat) (w : Word) :
    weight f w.reverse = weight (fun v => f v.reverse) w := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    rw [reverse_cons,weight_snoc,weight,ih,ih]
    simp only [reverse_cons]

/- Count occurrences of every accepted subword, with a separate copy for
each choice of positions. The definition agrees with avoidance at value zero. -/
open scoped Classical in
noncomputable def indicator (p : Property) (u : Word) : Nat := if p u then 1 else 0

noncomputable def occ (p : Property) := weight (indicator p)

@[simp] theorem indicator_one (h : p w) : indicator p w = 1 := by simp [indicator,h]
@[simp] theorem indicator_zero (h : ¬ p w) : indicator p w = 0 := by simp [indicator,h]

theorem occ_zero : occ p w = 0 ↔ Avoid p w := by
  simp [occ,weight_zero,indicator,Avoid]

theorem occ_reverse (rev : ∀ v, p v ↔ q v.reverse) (w : Word) : occ q w.reverse = occ p w := by
  unfold occ
  rw [weight_reverse]
  apply weight_congr
  intro v _
  by_cases h : p v
  · rw [indicator_one h, indicator_one ((rev _).mp h)]
  · rw [indicator_zero h, indicator_zero (fun s => h ((rev _).mpr s))]

theorem occ_append (ends : LocalEnds p) (zero : ¬ p []) (dis : Apart a b) :
    occ p (a ++ b) = occ p a + occ p b := by
  unfold occ
  rw [weight_append,← empty_weight (weight (indicator p) b) a,← weight_plus]
  apply weight_congr
  intro u su
  by_cases eu : u = []
  · subst u
    simp [indicator_zero zero]
  · rw [ite_eq_right eu,Nat.add_zero,← empty_weight (indicator p u) b]
    apply weight_congr
    intro v sv
    by_cases ev : v = []
    · simp [ev]
    · have np : ¬ p (u ++ v) := by
        intro h
        obtain ⟨i,m,t⟩ := ends _ _ eu ev h
        exact dis i (su.subset m) (sv.subset t)
      simp [ev,indicator_zero np]

/-- Completion weights for a fixed suffix. The suffix is mandatory, and
positions selected in the prefix are optional. -/
noncomputable def finish (p : Property) (w s : Word) :=
  weight (fun u => indicator p (u ++ s)) w

theorem finish_nil (p : Property) (w : Word) : finish p w [] = occ p w := by
  simp [finish,occ]

theorem finish_bound (p : Property) (w s : Word) : finish p w s ≤ 2 ^ w.length := by
  refine weight_bound _ (fun v => ?_)
  simp [indicator]
  split <;> omega

theorem finish_step (p : Property) (w s : Word) (x : Nat) :
    finish p (w ++ [x]) s = finish p w s + finish p w (x::s) := by
  simp only [finish,weight_snoc,append_assoc,singleton_append]

theorem full (p : Quad) (w : Word) (a b c d : Nat) :
    finish p.pat w [a,b,c,d] = (bif p.test a b c d then 1 else 0) := by
  unfold finish
  rw [← empty_weight (bif p.test a b c d then 1 else 0) w]
  apply weight_congr
  intro v _
  cases v with
  | nil =>
    have iff : p.pat [a,b,c,d] ↔ p.test a b c d = true := by
      constructor
      · rintro ⟨i,j,k,l,e,t⟩
        simp at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        exact t
      · exact fun t => ⟨a,b,c,d,rfl,t⟩
    simp [indicator,iff,Bool.cond_eq_ite]
  | cons x v =>
    have m : ¬ p.pat (x::v ++ [a,b,c,d]) := by
      rintro ⟨i,j,k,l,e,_⟩
      have h := congrArg length e
      simp at h
    rw [indicator_zero m,ite_eq_right (by simp)]

end Wilf.Occ

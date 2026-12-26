import Wilf.Residual

/-! One bit per ordered tuple over {0,...,11}. All tables are built from
predicates in Lean. In a row the last coordinate varies fastest. -/
namespace Wilf.Census
abbrev Test := Nat → Nat → Nat → Nat → Bool
def asRule (p : Test) : Rule := fun a b c d => p a b c d = true

def mask (k : Nat) := Nat.sub (Nat.shiftLeft 1 k) 1

@[simp] theorem test_mask (k i : Nat) : (mask k).testBit i = decide (i < k) := by
  change ((1 <<< k : Nat) - 1).testBit i = _
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

def pack (w : Nat) (f : Nat → Nat) (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i t => Nat.lor t (Nat.shiftLeft (Nat.land (mask w) (f i)) (Nat.mul w i))) n

theorem pack_succ (w : Nat) (f : Nat → Nat) (n : Nat) :
    pack w f (n+1) = pack w f n ||| ((mask w &&& f n) <<< (w*n)) := rfl

private theorem test_block (w i j n : Nat) (a : Nat) (hj : j < w) :
    ((mask w &&& a) <<< (w*n)).testBit (w*i+j) =
      if i = n then a.testBit j else false := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and,test_mask]
  by_cases h : i = n
  · subst n
    simp [hj]
  · rw [ite_eq_right h]
    by_cases l : i < n
    · have m := Nat.mul_le_mul_left w l
      rw [Nat.mul_succ] at m
      simp [show ¬ w * i + j ≥ w * n by omega]
    · have m := Nat.mul_le_mul_left w (show n+1 ≤ i by omega)
      rw [Nat.mul_succ] at m
      simp [show ¬ w * i + j - w * n < w by omega]

theorem test_pack (w : Nat) (f : Nat → Nat) (n i j : Nat) (hj : j < w) :
    (pack w f n).testBit (w*i+j) = if i < n then (f i).testBit j else false := by
  induction n with
  | zero =>
    change (0 : Nat).testBit _ = _
    simp
  | succ n ih =>
    rw [pack_succ,Nat.testBit_or,ih,test_block _ _ _ _ _ hj]
    by_cases h : i = n
    · subst n; simp
    · have e : i < n+1 ↔ i < n := by omega
      simp [h,e]

def row (f : Nat → Bool) :=
  pack 1 (fun d => bif f d then 1 else 0) 12
def square (f : Nat → Nat → Bool) := pack 12 (fun c => row (f c)) 12
def cube (f : Nat → Nat → Nat → Bool) := pack 144 (fun b => square (f b)) 12
def table (p : Test) := pack 1728 (fun a => cube (p a)) 12

theorem test_row (f : Nat → Bool) {d : Nat} (hd : d < 12) :
    (row f).testBit d = f d := by
  have e := test_pack 1 (fun a => bif f a then 1 else 0) 12 d 0 (by decide)
  unfold row
  simp only [Nat.one_mul,Nat.add_zero,hd,ite_true] at e
  rw [e]
  cases f d <;> rfl

theorem test_square (f : Nat → Nat → Bool) {c d : Nat} (hc : c < 12) (hd : d < 12) :
    (square f).testBit (12*c+d) = f c d := by
  rw [square,test_pack _ _ _ _ _ hd,ite_eq_left hc,test_row _ hd]

theorem test_cube (f : Nat → Nat → Nat → Bool) {b c d : Nat}
    (hb : b < 12) (hc : c < 12) (hd : d < 12) :
    (cube f).testBit (144*b+(12*c+d)) = f b c d := by
  rw [cube,test_pack _ _ _ _ _ (by omega),ite_eq_left hb,test_square _ hc hd]

theorem test_table (f : Test) {a b c d : Nat}
    (ha : a < 12) (hb : b < 12) (hc : c < 12) (hd : d < 12) :
    (table f).testBit (1728*a+(144*b+(12*c+d))) = f a b c d := by
  rw [table,test_pack _ _ _ _ _ (by omega),ite_eq_left ha,test_cube _ hb hc hd]

/-- Extract the x-th row of the next mask and take the union. -/
def update (t u width x : Nat) :=
  Nat.lor t (Nat.land (mask width) (Nat.shiftRight u (Nat.mul width x)))

theorem test_update (t u w x : Nat) {i : Nat} (h : i < w) :
    (update t u w x).testBit i = (t.testBit i || u.testBit (w*x+i)) := by
  change (t ||| (mask w &&& (u >>> (w*x)))).testBit i = _
  rw [Nat.testBit_or,Nat.testBit_and,test_mask,Nat.testBit_shiftRight]
  simp [h]

def free (b x : Nat) := Nat.beq (Nat.land b (Nat.shiftLeft 1 x)) 0

theorem free_iff (b x : Nat) : free b x = true ↔ ¬ b.testBit x = true := by
  rw [free,Nat.beq_eq]
  change b &&& (1 <<< x : Nat) = 0 ↔ _
  rw [Nat.one_shiftLeft]
  constructor
  · intro e
    have v := congrArg (fun a : Nat => a.testBit x) e
    simp [Nat.testBit_and] at v
    simp [v]
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases q : x = i
    · subst i
      simp [Bool.eq_false_iff.mpr e]
    · simp [q]

def initial := cube (fun x y z => Nat.beq x z && Nat.ble (Nat.add x 1) y)

end Wilf.Census

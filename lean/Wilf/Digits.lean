import Wilf.Bits

/-! Decimal alphabet, ten *bits* per digit. No carry is assumed. It follows
from the bound on the total number of choices in a proper prefix. -/
namespace Wilf.Digits
open Census

def digit (v i : Nat) := (v / 1024^i) % 1024

theorem bit_digit (v i j : Nat) :
    (digit v i).testBit j = (decide (j < 10) && v.testBit (10*i+j)) := by
  have z : 1024 = 2 ^ 10 := by decide
  rw [digit,z,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]

theorem digit_zero (i : Nat) : digit 0 i = 0 := by simp [digit]

private theorem no_carry (a b i : Nat) (h : ∀ j < i, digit a j + digit b j < 1024) :
    (a+b)/1024^i = a/1024^i + b/1024^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have z := h i (by omega)
    unfold digit at z
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,ih (fun j k => h j (by omega)),
      Nat.add_div (by decide : 0 < 1024),ite_eq_right (by omega),Nat.add_zero]

theorem digit_add (a b i : Nat) (h : ∀ j ≤ i, digit a j + digit b j < 1024) :
    digit (a+b) i = digit a i + digit b i := by
  unfold digit
  rw [no_carry a b i (fun j l => h _ (by omega)),Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i (Nat.le_refl _))

def readRow (u w x : Nat) :=
  Nat.land (mask w) (Nat.shiftRight u (Nat.mul w x))

theorem digit_row (u w x i : Nat) (h : i < w) :
    digit (readRow u (10*w) x) i = digit u (w*x+i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_digit,bit_digit]
  by_cases e : j < 10
  · change (decide (j < 10) && (mask (10*w) &&& (u >>> (10*w*x))).testBit _) = _
    rw [Nat.testBit_and,test_mask,Nat.testBit_shiftRight,Nat.mul_assoc,Nat.mul_add]
    simp [e,show 10*i+j < 10*w by omega,Nat.add_assoc]
  · simp [e]

def put (t u w x : Nat) := Nat.add t (readRow u w x)

theorem digit_put (a b w x i : Nat) (h : i < w)
    (le : ∀ j < w, digit a j + digit b (w*x+j) < 1024) :
    digit (put a b (10*w) x) i = digit a i + digit b (w*x+i) := by
  unfold put
  change digit (a + _) i = _
  rw [digit_add,digit_row _ _ _ _ h]
  intro j k
  have l : j < w := by omega
  rw [digit_row _ _ _ _ l]
  exact le _ l

def packed (r : Test) :=
  pack 10000 (fun a => pack 1000 (fun b => pack 100 (fun c =>
    pack 10 (fun d => bif r a b c d then 1 else 0) 10) 10) 10) 10

theorem packed_spec (r : Test) {a b c d : Nat}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) :
    digit (packed r) (1000*a+(100*b+(10*c+d))) = (bif r a b c d then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_digit,packed]
  by_cases h : j < 10
  · have e : 10*(1000*a+(100*b+(10*c+d)))+j =
        10000*a+(1000*b+(100*c+(10*d+j))) := by omega
    rw [e,test_pack _ _ _ _ _ (by omega),ite_eq_left ha,
      test_pack _ _ _ _ _ (by omega),ite_eq_left hb,
      test_pack _ _ _ _ _ (by omega),ite_eq_left hc,
      test_pack _ _ _ _ _ h,ite_eq_left hd]
    simp [h]
  · have k : j ≠ 0 := by omega
    have t : (1 : Nat).testBit j = false := by
      have g := Nat.testBit_two_pow (n := 0) (m := j)
      simpa [Ne.symm k] using g
    cases r a b c d <;> simp [h,t]

end Wilf.Digits

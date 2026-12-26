import Wilf.Sums

namespace Wilf.Polys
open List Moments

def once (v : Nat) (l : List Nat) : List Nat :=
  Nat.casesOn (motive := fun _ => List Nat) (Nat.add v 1) [] (fun i => i :: l)

noncomputable def literalKeys (r : Nat) :=
  List.rec (motive := fun _ : List (List Nat) => List Nat)
    [] (fun l _ acc => once (moment r l) acc)

theorem literal_eq (r : Nat) (l : List (List Nat)) : literalKeys r l = l.map (moment r) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change moment r x :: literalKeys r l = _
    rw [ih,map_cons]

def different : List Nat → Bool
  | [] => true
  | a::l => (l.all fun i => !(Nat.beq i a)) && different l

theorem different_correct {l : List Nat} (e : different l = true) : l.Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons a l ih =>
    rw [different,Bool.and_eq_true] at e
    apply nodup_cons.mpr
    refine ⟨?_,ih e.2⟩
    intro m
    have t := all_eq_true.mp e.1 a m
    simp at t

noncomputable def cleanTest (r : Nat) : Bool := different (literalKeys r ledger)

theorem good {r : Nat} (h : cleanTest r = true) : (ledger.map (moment r)).Nodup := by
  rw [← literal_eq]
  exact different_correct h

def pairKey (l : List Nat) := moment 2 l - moment 1 l

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordered_test : chain 79 ledger = true := by decide +kernel
theorem pairs_test : (ledger.map pairKey).Nodup := by decide +kernel
private def allFree (xs : List Nat) : Prop := ∀ i ∈ xs, cleanTest i = true
private theorem joined {xs ys : List Nat} (f : allFree xs) (g : allFree ys) :
    allFree (xs ++ ys) := by
  intro i m
  exact (mem_append.mp m).elim (f i) (g i)

private theorem block00 : allFree [2,3,4,5,6,7,8] :=
  all_eq_true.mp (by decide +kernel : ([2,3,4,5,6,7,8].all cleanTest) = true)

private theorem block01 : allFree [9,10,11,12,13,14,15] :=
  all_eq_true.mp (by decide +kernel : ([9,10,11,12,13,14,15].all cleanTest) = true)

private theorem block02 : allFree [16,17,18,19,20,21,22] :=
  all_eq_true.mp (by decide +kernel : ([16,17,18,19,20,21,22].all cleanTest) = true)

private theorem block03 : allFree [23,24,25,26,27,28,29] :=
  all_eq_true.mp (by decide +kernel : ([23,24,25,26,27,28,29].all cleanTest) = true)

private theorem block04 : allFree [30,31,32,33,34,35,36] :=
  all_eq_true.mp (by decide +kernel : ([30,31,32,33,34,35,36].all cleanTest) = true)

private theorem block05 : allFree [37,38,39,40,41,42,43] :=
  all_eq_true.mp (by decide +kernel : ([37,38,39,40,41,42,43].all cleanTest) = true)

private theorem block06 : allFree [44,45,46,47,48,49,50] :=
  all_eq_true.mp (by decide +kernel : ([44,45,46,47,48,49,50].all cleanTest) = true)

private theorem block07 : allFree [51,52,53,54,55,56,57] :=
  all_eq_true.mp (by decide +kernel : ([51,52,53,54,55,56,57].all cleanTest) = true)

private theorem block08 : allFree [58,59,60,61,62,63,64] :=
  all_eq_true.mp (by decide +kernel : ([58,59,60,61,62,63,64].all cleanTest) = true)

private theorem block09 : allFree [65,66,67,68,69,70,71] :=
  all_eq_true.mp (by decide +kernel : ([65,66,67,68,69,70,71].all cleanTest) = true)

private theorem block10 : allFree [72,73,74,75,76,77,78] :=
  all_eq_true.mp (by decide +kernel : ([72,73,74,75,76,77,78].all cleanTest) = true)

private def tested := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78]
private theorem initial_test : allFree tested :=
  joined block00 (joined block01 (joined block02 (joined block03 (joined block04 (joined block05 (joined block06 (joined block07 (joined block08 (joined block09 (block10))))))))))
private theorem indices : (range 77).map (·+2) = tested := by decide +kernel

theorem separates (r : Nat) (h : 2 ≤ r) : (ledger.map (moment r)).Nodup := by
  by_cases e : 79 ≤ r
  · exact nodup_forever ordered_test r e
  · have m : r-2 ∈ range 77 := mem_range.mpr (by omega)
    have t : r ∈ tested := by
      rw [← indices]
      exact mem_map.mpr ⟨_,m,Nat.sub_add_cancel h⟩
    exact good (initial_test _ t)

#print axioms separates
end Wilf.Polys

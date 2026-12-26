import Wilf.Redundant

/-! The complete list, in strictly increasing order of the proposed counts.
The list is only data. Verified.lean proves every entry from the definitions. -/
namespace Wilf.Quad
open List

structure Row where
  rep : Quad
  extra : List Quad
  value : Nat
  deriving Repr, DecidableEq

def Row.group (r : Row) := r.rep :: r.extra

def rows : List Row :=
  [⟨⟨0,0,1,2⟩,[],4084⟩,
   ⟨⟨0,1,2,3⟩,[],120764⟩,
   ⟨⟨0,0,2,1⟩,[],208012⟩,
   ⟨⟨0,0,1,1⟩,[],297829⟩,
   ⟨⟨0,1,1,2⟩,[],423377⟩,
   ⟨⟨0,2,1,3⟩,[],764374⟩,
   ⟨⟨0,0,0,1⟩,[],812666⟩,
   ⟨⟨0,1,3,2⟩,[],974427⟩,
   ⟨⟨0,1,2,2⟩,[],1208525⟩,
   ⟨⟨1,0,2,3⟩,[],2347272⟩,
   ⟨⟨0,2,3,1⟩,[],2536077⟩,
   ⟨⟨0,2,2,1⟩,[],2819947⟩,
   ⟨⟨0,1,1,1⟩,[],3176982⟩,
   ⟨⟨1,0,3,2⟩,[],3628123⟩,
   ⟨⟨1,1,0,2⟩,[],3629922⟩,
   ⟨⟨0,0,0,0⟩,[],3806339⟩,
   ⟨⟨1,2,0,3⟩,[],3836752⟩,
   ⟨⟨1,0,2,2⟩,[],4064995⟩,
   ⟨⟨0,2,1,1⟩,[⟨0,2,1,2⟩],4213597⟩,
   ⟨⟨0,3,1,2⟩,[⟨0,3,2,1⟩],4519321⟩,
   ⟨⟨1,1,2,0⟩,[],4651216⟩,
   ⟨⟨1,0,0,2⟩,[],4697007⟩,
   ⟨⟨1,0,1,2⟩,[],4766681⟩,
   ⟨⟨1,2,3,0⟩,[],5024621⟩,
   ⟨⟨1,2,2,0⟩,[],5374913⟩,
   ⟨⟨2,0,1,3⟩,[],5399090⟩,
   ⟨⟨2,1,0,3⟩,[],5399189⟩,
   ⟨⟨1,1,1,0⟩,[],5713839⟩,
   ⟨⟨1,2,0,2⟩,[],5879396⟩,
   ⟨⟨2,1,3,0⟩,[],5946200⟩,
   ⟨⟨2,0,3,1⟩,[],5946475⟩,
   ⟨⟨1,3,2,0⟩,[],5948864⟩,
   ⟨⟨1,3,0,2⟩,[],5948939⟩,
   ⟨⟨1,2,0,0⟩,[],5971263⟩,
   ⟨⟨1,1,0,0⟩,[],5978257⟩,
   ⟨⟨1,0,0,1⟩,[],6278750⟩,
   ⟨⟨1,0,1,1⟩,[⟨1,1,0,1⟩],6303056⟩,
   ⟨⟨1,0,0,0⟩,[],6323876⟩,
   ⟨⟨2,2,0,1⟩,[⟨2,2,1,0⟩],6333090⟩,
   ⟨⟨2,3,0,1⟩,[⟨2,3,1,0⟩],6357166⟩,
   ⟨⟨2,1,1,0⟩,[],6460361⟩,
   ⟨⟨2,0,0,1⟩,[],6468579⟩,
   ⟨⟨2,0,2,1⟩,[⟨2,1,2,0⟩],6489096⟩,
   ⟨⟨2,0,1,1⟩,[],6521248⟩,
   ⟨⟨2,1,0,0⟩,[],6538642⟩,
   ⟨⟨2,0,1,2⟩,[⟨2,1,0,2⟩],6624431⟩,
   ⟨⟨2,1,0,1⟩,[],6659307⟩,
   ⟨⟨3,1,0,2⟩,[],6750108⟩,
   ⟨⟨3,2,0,1⟩,[⟨3,2,1,0⟩],6751299⟩,
   ⟨⟨3,0,1,2⟩,[],6751302⟩,
   ⟨⟨3,0,2,1⟩,[],6756082⟩,
   ⟨⟨3,1,2,0⟩,[],6757282⟩,
   ⟨⟨0,0,1,0⟩,[⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,2,0,1⟩,⟨0,2,1,0⟩,⟨1,0,1,0⟩,⟨1,0,2,0⟩,⟨1,0,2,1⟩,⟨1,2,0,1⟩,⟨1,2,1,0⟩,⟨2,0,1,0⟩],6890723⟩]

def flat : List Quad := rows.flatMap Row.group
def keys : List Nat := rows.map Row.value
def sizeCount (n : Nat) := (rows.filter fun r => r.group.length == n).length

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row_sizes :
    rows.length = 53 ∧ flat.length = 75 ∧
    sizeCount 1 = 44 ∧ sizeCount 2 = 8 ∧ sizeCount 15 = 1 := by
  decide +kernel

theorem no_repetitions : flat.Nodup := by decide +kernel
theorem distinct_keys : keys.Nodup := by decide +kernel
theorem flat_std : flat.all standardB = true := by decide +kernel

theorem coverage (p : Quad) : p ∈ flat ↔ p.Standard := by
  have sub : flat ⊆ standards := by
    intro q m
    exact all_standard.mpr (standardB_iff.mp (all_eq_true.mp flat_std q m))
  constructor
  · exact fun m => all_standard.mp (sub m)
  · intro h
    apply Classical.byContradiction
    intro n
    have longer := nodup_cons.mpr ⟨n,no_repetitions⟩
    have a : p :: flat ⊆ standards := by
      intro i k
      rcases mem_cons.mp k with rfl|m
      · exact all_standard.mpr h
      · exact sub m
    have le := longer.length_le_of_subset a
    rw [length_cons,row_sizes.2.1,standards_size.2] at le
    omega

instance (p : Quad) : Decidable p.Has010 := by unfold Has010; infer_instance

def redTest (r : Row) : Bool :=
  r.group.all fun p => decide (p.Has010 ↔ r.value = 6890723)

theorem red_test : rows.all redTest = true := by decide +kernel

theorem red_spec {r : Row} {p : Quad} (h : r ∈ rows) (m : p ∈ r.group) :
    p.Has010 ↔ r.value = 6890723 :=
  of_decide_eq_true (all_eq_true.mp (all_eq_true.mp red_test r h) p m)

end Wilf.Quad

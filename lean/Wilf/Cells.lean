import Wilf.Joint
namespace Wilf.Joint
open List
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def left : Quad := ⟨3,0,1,2⟩
def right : Quad := ⟨3,2,0,1⟩

def profile : List Cells :=
  [(1,0,0,0),(1,0,0,0),(2,0,0,0),(5,0,0,0),(15,0,0,0),(53,0,0,0),
   (215,0,0,0),(979,0,0,0),(4920,1,1,0),(26925,33,33,1),
   (158651,637,637,33),(996871,9598,9598,717),(6624969,126330,126333,13091)]

theorem initial11 :
    (range 12).map (compute left right) = profile.take 12 := by decide +kernel

theorem union12 : Census.fast (union left right) 12 = 6624969 := by decide +kernel
theorem total12 : Census.fast emptyTest 12 = 6890723 := by decide +kernel

theorem compute12 : compute left right 12 = (6624969,126330,126333,13091) := by
  have a : left.eval 12 = 6751302 := (left.eval_eq (by decide)).symm.trans Quad.a3012
  have b : right.eval 12 = 6751299 := (right.eval_eq (by decide)).symm.trans Quad.a3201
  simp only [compute,a,b,union12,total12]

theorem all_cells : (range 13).map (cells left right) = profile := by
  have e : (range 13).map (compute left right) = profile := by
    rw [show 13 = Nat.succ 12 from rfl,range_succ,map_append,initial11,map_singleton,compute12]
    rfl
  rw [← e]
  exact map_inj_left.mpr (fun n h => cells_eq _ _ (Nat.le_of_lt_succ (mem_range.mp h)))

theorem cells12 : cells left right 12 = (6624969,126330,126333,13091) :=
  (cells_eq _ _ (Nat.le_refl _)).trans compute12

#print axioms all_cells
#print axioms cells12
end Wilf.Joint

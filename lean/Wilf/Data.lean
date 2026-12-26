import Wilf.Classification
import Wilf.Prefix01
import Wilf.Prefix02
import Wilf.Prefix03
import Wilf.Prefix04
import Wilf.Prefix05
import Wilf.Prefix06
import Wilf.Prefix07
import Wilf.Prefix08
import Wilf.Prefix09

namespace Wilf.Quad
open List
/-- Index 0 is the empty sequence. Index 12 is included and is checked in
the main classification. All 13 entries are proved here. -/
def fullData : List (Row × List Nat) :=
  rows.zip [[1,1,2,5,12,27,58,121,248,503,1014,2037,4084],
            [1,1,2,5,14,42,129,400,1246,3894,12204,38346,120764],
            [1,1,2,5,14,42,132,429,1430,4862,16796,58786,208012],
            [1,1,2,5,13,35,100,309,1041,3821,15198,65061,297829],
            [1,1,2,5,13,37,114,379,1353,5173,21118,91781,423377],
            [1,1,2,5,15,51,186,707,2763,11024,44714,183830,764374],
            [1,1,2,5,12,34,110,394,1549,6648,30830,153285,812666],
            [1,1,2,5,15,51,188,731,2950,12235,51822,223191,974427],
            [1,1,2,5,14,44,152,571,2315,10072,46791,231091,1208525],
            [1,1,2,5,15,53,212,920,4202,19835,95802,470859,2347272],
            [1,1,2,5,15,52,201,845,3801,18089,90316,470010,2536077],
            [1,1,2,5,15,52,201,847,3836,18489,94153,503775,2819947],
            [1,1,2,5,14,46,172,718,3300,16512,89148,515659,3176982],
            [1,1,2,5,15,53,214,955,4580,23132,121383,655899,3628123],
            [1,1,2,5,15,53,212,928,4362,21770,114496,631077,3629922],
            [1,1,2,5,14,47,181,776,3650,18652,102748,606078,3806339],
            [1,1,2,5,15,53,213,943,4496,22736,120723,668311,3836752],
            [1,1,2,5,15,53,213,943,4502,22869,122596,690063,4064995],
            [1,1,2,5,15,52,203,877,4140,21147,115975,678570,4213597],
            [1,1,2,5,15,53,214,958,4650,24103,131974,757011,4519321],
            [1,1,2,5,15,53,213,947,4574,23707,130671,760682,4651216],
            [1,1,2,5,15,53,212,935,4483,23156,128006,753260,4697007],
            [1,1,2,5,15,53,212,936,4497,23292,129147,762265,4766681],
            [1,1,2,5,15,53,214,961,4703,24720,138102,813649,5024621],
            [1,1,2,5,15,53,214,962,4727,25053,141804,850634,5374913],
            [1,1,2,5,15,53,215,976,4846,25853,146307,870115,5399090],
            [1,1,2,5,15,53,215,976,4846,25853,146307,870118,5399189],
            [1,1,2,5,15,53,214,963,4748,25338,145042,884453,5713839],
            [1,1,2,5,15,53,214,964,4764,25522,146907,902262,5879396],
            [1,1,2,5,15,53,215,977,4875,26303,151667,926150,5946200],
            [1,1,2,5,15,53,215,977,4875,26303,151667,926158,5946475],
            [1,1,2,5,15,53,215,977,4875,26304,151686,926390,5948864],
            [1,1,2,5,15,53,215,977,4875,26304,151686,926392,5948939],
            [1,1,2,5,15,53,214,964,4767,25581,147686,911038,5971263],
            [1,1,2,5,15,53,214,964,4768,25596,147827,912109,5978257],
            [1,1,2,5,15,53,214,966,4800,25953,151330,944799,6278750],
            [1,1,2,5,15,53,214,966,4801,25971,151552,947187,6303056],
            [1,1,2,5,15,53,214,966,4802,25988,151753,949283,6323876],
            [1,1,2,5,15,53,215,978,4897,26612,155267,964381,6333090],
            [1,1,2,5,15,53,215,978,4898,26633,155536,967116,6357166],
            [1,1,2,5,15,53,215,978,4899,26664,156099,975211,6460361],
            [1,1,2,5,15,53,215,978,4899,26665,156129,975764,6468579],
            [1,1,2,5,15,53,215,978,4900,26684,156358,978043,6489096],
            [1,1,2,5,15,53,215,978,4900,26689,156495,980370,6521248],
            [1,1,2,5,15,53,215,978,4900,26691,156557,981533,6538642],
            [1,1,2,5,15,53,215,978,4902,26737,157221,989434,6624431],
            [1,1,2,5,15,53,215,978,4903,26758,157506,992703,6659307],
            [1,1,2,5,15,53,215,979,4921,26958,159287,1006423,6750108],
            [1,1,2,5,15,53,215,979,4921,26958,159288,1006469,6751299],
            [1,1,2,5,15,53,215,979,4921,26958,159288,1006469,6751302],
            [1,1,2,5,15,53,215,979,4921,26959,159314,1006870,6756082],
            [1,1,2,5,15,53,215,979,4921,26959,159315,1006916,6757282],
            [1,1,2,5,15,53,215,979,4922,26992,159958,1016784,6890723]]

def Accurate (t : Row × List Nat) : Prop :=
  (range 13).map t.1.rep.A = t.2

inductive CheckedData : List (Row × List Nat) → Prop where
  | nil : CheckedData []
  | cons {r : Row × List Nat} {rs} : Accurate r → CheckedData rs → CheckedData (r::rs)

theorem CheckedData.get {xs} (h : CheckedData xs) :
    ∀ a ∈ xs, Accurate a := by
  induction h with
  | nil => simp
  | cons f _ ih =>
    intro a m
    rcases mem_cons.mp m with rfl|k
    · exact f
    · exact ih a k

theorem verified_line {p : Quad} {q : List Quad} {l : List Nat} {x : Nat}
    (a : (range 12).map p.eval = l) (b : p.A 12 = x) :
    Accurate (⟨p,q,x⟩,l ++ [x]) := by
  change (range 13).map p.A = _
  have e : (range 12).map p.A = l :=
    (map_inj_left.mpr (fun i m => eval_eq p (Nat.le_of_lt (mem_range.mp m)))).trans a
  rw [show 13 = Nat.succ 12 from rfl,range_succ,map_append,e,map_singleton,b]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem all_accurate : CheckedData fullData := by
  unfold fullData rows
  refine .cons (verified_line (q := _) pre0012 a0012) ?_
  refine .cons (verified_line (q := _) pre0123 a0123) ?_
  refine .cons (verified_line (q := _) pre0021 a0021) ?_
  refine .cons (verified_line (q := _) pre0011 a0011) ?_
  refine .cons (verified_line (q := _) pre0112 a0112) ?_
  refine .cons (verified_line (q := _) pre0213 a0213) ?_
  refine .cons (verified_line (q := _) pre0001 a0001) ?_
  refine .cons (verified_line (q := _) pre0132 a0132) ?_
  refine .cons (verified_line (q := _) pre0122 a0122) ?_
  refine .cons (verified_line (q := _) pre1023 a1023) ?_
  refine .cons (verified_line (q := _) pre0231 a0231) ?_
  refine .cons (verified_line (q := _) pre0221 a0221) ?_
  refine .cons (verified_line (q := _) pre0111 a0111) ?_
  refine .cons (verified_line (q := _) pre1032 a1032) ?_
  refine .cons (verified_line (q := _) pre1102 a1102) ?_
  refine .cons (verified_line (q := _) pre0000 a0000) ?_
  refine .cons (verified_line (q := _) pre1203 a1203) ?_
  refine .cons (verified_line (q := _) pre1022 a1022) ?_
  refine .cons (verified_line (q := _) pre0211 a0211) ?_
  refine .cons (verified_line (q := _) pre0312 a0312) ?_
  refine .cons (verified_line (q := _) pre1120 a1120) ?_
  refine .cons (verified_line (q := _) pre1002 a1002) ?_
  refine .cons (verified_line (q := _) pre1012 a1012) ?_
  refine .cons (verified_line (q := _) pre1230 a1230) ?_
  refine .cons (verified_line (q := _) pre1220 a1220) ?_
  refine .cons (verified_line (q := _) pre2013 a2013) ?_
  refine .cons (verified_line (q := _) pre2103 a2103) ?_
  refine .cons (verified_line (q := _) pre1110 a1110) ?_
  refine .cons (verified_line (q := _) pre1202 a1202) ?_
  refine .cons (verified_line (q := _) pre2130 a2130) ?_
  refine .cons (verified_line (q := _) pre2031 a2031) ?_
  refine .cons (verified_line (q := _) pre1320 a1320) ?_
  refine .cons (verified_line (q := _) pre1302 a1302) ?_
  refine .cons (verified_line (q := _) pre1200 a1200) ?_
  refine .cons (verified_line (q := _) pre1100 a1100) ?_
  refine .cons (verified_line (q := _) pre1001 a1001) ?_
  refine .cons (verified_line (q := _) pre1011 a1011) ?_
  refine .cons (verified_line (q := _) pre1000 a1000) ?_
  refine .cons (verified_line (q := _) pre2201 a2201) ?_
  refine .cons (verified_line (q := _) pre2301 a2301) ?_
  refine .cons (verified_line (q := _) pre2110 a2110) ?_
  refine .cons (verified_line (q := _) pre2001 a2001) ?_
  refine .cons (verified_line (q := _) pre2021 a2021) ?_
  refine .cons (verified_line (q := _) pre2011 a2011) ?_
  refine .cons (verified_line (q := _) pre2100 a2100) ?_
  refine .cons (verified_line (q := _) pre2012 a2012) ?_
  refine .cons (verified_line (q := _) pre2101 a2101) ?_
  refine .cons (verified_line (q := _) pre3102 a3102) ?_
  refine .cons (verified_line (q := _) pre3201 a3201) ?_
  refine .cons (verified_line (q := _) pre3012 a3012) ?_
  refine .cons (verified_line (q := _) pre3021 a3021) ?_
  refine .cons (verified_line (q := _) pre3120 a3120) ?_
  refine .cons (verified_line (q := _) pre0010 a0010) ?_
  exact .nil

theorem all_data : fullData.map Prod.fst = rows := by decide +kernel

theorem all_thirteen (r : Row) (l : List Nat) (h : (r,l) ∈ fullData) (p : Quad) (m : p ∈ r.group) :
    (range 13).map p.A = l := by
  have hr : r ∈ rows := by
    rw [← all_data]
    exact mem_map.mpr ⟨_,h,rfl⟩
  exact (map_inj_left.mpr (fun i _ => show p.A i = r.rep.A i from same_row hr m i)).trans
    (all_accurate.get _ h)

#print axioms all_thirteen
end Wilf.Quad

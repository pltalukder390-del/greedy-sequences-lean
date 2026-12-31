module

public import FollowUp.SliceValidator
public import FollowUp.BilateralSeeds
public import FollowUp.CenterExclusions

/-!
# All 43 labelled bilateral solutions on the grid

The completeness of the list and the validity of every entry are proved
by reduction and separate lemmas.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral.Census
open Thirds Columns

abbrev Entry := Triple × ℕ × List ℤ
abbrev Key := Triple × List ℤ

def rows : List Entry :=
  [((1,1,0),2,[-1,2]),
   ((1,1,1),6,[-2,1]),
   ((1,2,0),4,[-2,-1,1,2]),
   ((1,2,2),4,[-2,-1,1,2]),
   ((1,3,0),97,[-4,-2,-1,2,4,5]),
   ((1,3,0),1314,[-6,-3,-2,1,2,4]),
   ((1,3,3),545,[-4,-2,-1,2,3,6]),
   ((1,3,3),1316,[-5,-4,-2,1,2,4]),
   ((1,4,0),1092,[-5,-4,-2,-1,1,2,4,5]),
   ((1,4,0),1108,[-6,-5,-3,-1,1,2,4,5]),
   ((1,4,0),2374,[-7,-4,-2,-1,1,3,6,7]),
   ((1,4,0),9284,[-5,-4,-2,-1,1,2,4,7]),
   ((1,4,0),9300,[-6,-5,-3,-1,1,2,4,7]),
   ((1,4,0),12422,[-7,-4,-2,-1,2,3,4,8]),
   ((1,4,2),1092,[-5,-4,-2,-1,1,2,4,5]),
   ((1,4,2),1096,[-6,-5,-2,-1,1,2,4,5]),
   ((1,4,2),2116,[-5,-4,-2,-1,1,2,5,6]),
   ((1,4,2),2120,[-6,-5,-2,-1,1,2,5,6]),
   ((1,4,4),1092,[-5,-4,-2,-1,1,2,4,5]),
   ((1,4,4),1094,[-7,-4,-2,-1,1,2,4,5]),
   ((1,4,4),1348,[-5,-4,-2,-1,1,3,5,6]),
   ((1,4,4),1350,[-7,-4,-2,-1,1,3,5,6]),
   ((1,4,4),9304,[-7,-6,-3,-1,1,2,4,7]),
   ((1,4,4),25731,[-8,-4,-3,-2,1,2,4,7]),
   ((2,3,0),1060,[-5,-4,-2,1,2,3]),
   ((2,3,3),96,[-3,-2,-1,2,4,5]),
   ((3,1,0),304,[-3,-2,-1,3,4,6]),
   ((3,1,1),2097,[-6,-4,-3,1,2,3]),
   ((3,2,0),273,[-4,-2,-1,1,2,4]),
   ((3,2,0),274,[-5,-2,-1,1,2,4]),
   ((3,2,2),273,[-4,-2,-1,1,2,4]),
   ((3,2,2),529,[-4,-2,-1,1,2,5]),
   ((3,4,0),1092,[-5,-4,-2,-1,1,2,4,5]),
   ((3,4,2),1092,[-5,-4,-2,-1,1,2,4,5]),
   ((3,4,4),1092,[-5,-4,-2,-1,1,2,4,5]),
   ((4,1,0),4244,[-6,-5,-3,-1,2,3,4,6]),
   ((4,1,0),4304,[-5,-4,-3,-1,3,4,5,7]),
   ((4,1,0),4482,[-6,-3,-2,-1,2,4,5,7]),
   ((4,1,1),17793,[-6,-4,-3,-2,1,3,5,6]),
   ((4,1,1),24721,[-7,-5,-4,-2,1,2,3,6]),
   ((4,1,1),33217,[-7,-5,-4,-3,1,3,4,5]),
   ((4,3,0),4689,[-6,-4,-3,-1,1,4,5,7]),
   ((4,3,3),4449,[-7,-5,-4,-1,1,3,4,6])]

def keys : List Key := rows.map fun t => (t.1,t.2.2)

def check (a : Entry) : Bool :=
  let ((d,e,j),r,L) := a
  let m := max d e
  decide ((d,e,j) ∈ grid23) && decide (decodedList m r=L) &&
    decide (central m (fromList m L)=L) && testInterval d e j m (fromList m L)

def mask (t : Triple) : List Entry → ℕ
  | [] => 0
  | a::L => (if a.1=t then 2^a.2.1 else 0) ||| mask t L

def verified (t : Triple) : Bool :=
  let (d,e,j) := t
  allowed (max d e) d e j == mask t rows

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem distinct : keys.length = 43 ∧ keys.Nodup := by decide +kernel
theorem valid : rows.all check = true := by decide +kernel
theorem complete : grid23.all verified = true := by decide +kernel

end Greedy.Bilateral.Census

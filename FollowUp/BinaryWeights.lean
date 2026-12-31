module

public import FollowUp.Stationary
public import FollowUp.Nineteen
public import FollowUp.FiftyFour

/-!
# Integer stationary measures for the two binary machines

One equation per state checks the incoming weights. All sums and
the two final output masses use integer arithmetic.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary

namespace ST

def weights (i : Q) : ℤ :=
  ([0,128,64,64,57,32,32,30,
    24,35,20,12,12,10,16,6,
    10,5,5] : List ℤ)[i.val]?.getD 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem stationary : machine.Balanced weights 322 562 := by decide +kernel

theorem synchronizing : machine.Reset 11 :=
  ⟨1756,by decide,4,reset⟩

end ST

namespace TU

def weights (i : Q) : ℤ :=
  ([0,1187772,5131552,597950,2565776,298975,1033984,1282888,
    1576576,1328696,1040384,516992,516992,920356,1125089,788288,
    796416,520192,258496,656704,258496,387744,1549586,1089992,
    523392,959460,260096,325120,260096,696183,1601024,673602,
    815433,1357984,261696,1133870,1625976,162560,130048,130048,
    820832,1613500,678992,130848,495760,81280,65024,587376,
    264136,40640,32512,293688,16256,8128] : List ℤ)[i.val]?.getD 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem stationary : machine.Balanced weights 30163968 41475456 := by decide +kernel

theorem synchronizing : machine.Reset 10 :=
  ⟨602,by decide,2,reset⟩

end TU

end Greedy.Binary

module

public import FollowUp.WideData.Morph0
public import FollowUp.WideData.Morph1
public import FollowUp.WideData.Morph2
public import FollowUp.WideData.Morph3
public import FollowUp.WideData.Order0
public import FollowUp.WideData.Order1

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair.Binary
open Ternary

theorem reduced : S.Valid store := S.checked store origin
  (Holds.join (Holds.join (Holds.join segmentMorph0 segmentMorph1) segmentMorph2) segmentMorph3)
  (Holds.join segmentOrder0 segmentOrder1)

end Greedy.DyadicPair.Binary

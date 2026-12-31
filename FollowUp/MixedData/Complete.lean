module

public import FollowUp.MixedData.Blocks0
public import FollowUp.MixedData.Blocks1
public import FollowUp.MixedData.Relation0
public import FollowUp.MixedData.Relation1
public import FollowUp.MixedData.Relation2
public import FollowUp.MixedData.Relation3
public import FollowUp.MixedData.Relation4
public import FollowUp.MixedData.Relation5
public import FollowUp.MixedData.Relation6
public import FollowUp.MixedData.Relation7
public import FollowUp.MixedData.Relation8
public import FollowUp.MixedData.Relation9

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact.Data
open Ternary

theorem valid : G.Valid :=
  G.checked 17 start
    (Holds.join segmentBlocks0 segmentBlocks1)
    (Holds.join (Holds.join (Holds.join (Holds.join (Holds.join (Holds.join (Holds.join (Holds.join (Holds.join segmentRelation0 segmentRelation1) segmentRelation2) segmentRelation3) segmentRelation4) segmentRelation5) segmentRelation6) segmentRelation7) segmentRelation8) segmentRelation9)

end Greedy.Mixed.Exact.Data

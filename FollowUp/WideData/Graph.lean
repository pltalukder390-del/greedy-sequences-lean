module

public import FollowUp.WideData.Rows0
public import FollowUp.WideData.Rows1
public import FollowUp.WideData.Rows2
public import FollowUp.WideData.Rows3
public import FollowUp.WideData.Edges0
public import FollowUp.WideData.Edges1
public import FollowUp.WideData.Edges2
public import FollowUp.WideData.Edges3

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair.Binary
open Ternary

theorem valid : D.Valid := D.checked init
  (Holds.join (Holds.join (Holds.join segmentRows0 segmentRows1) segmentRows2) segmentRows3)
  (Holds.join (Holds.join (Holds.join segmentEdges0 segmentEdges1) segmentEdges2) segmentEdges3)

end Greedy.DyadicPair.Binary

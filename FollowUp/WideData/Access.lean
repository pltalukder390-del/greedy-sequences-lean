module

public import FollowUp.WideData.Path0
public import FollowUp.WideData.Path1

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair.Binary
open Ternary

theorem pathsChecked : R.Valid S := R.checked S phases
  (Holds.join segmentPath0 segmentPath1)

end Greedy.DyadicPair.Binary

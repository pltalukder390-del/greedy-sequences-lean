module

public import FollowUp.MixedSeed
public import FollowUp.MixedData.Complete

/-!
# The exact maximum in the first row of Observation 7.8
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

open Exact Data

/-- A sharp result for the first pair in Thanh's Observation 7.8. -/
theorem sharp_first :
    (∃! a, Run firstRule (shift 3) a) ∧
    ∀ a, Run firstRule (shift 3) a →
      IsGreatest (Set.range (fun i : ℕ => a (i+1)-a i)) 9 ∧
      a 35382=74011 ∧ a 35383=74020 := by
  refine ⟨first_row.1,fun a r => ?_⟩
  have w := witness r
  refine ⟨⟨⟨35382,?_⟩,?_⟩,w⟩
  · change a 35383-a 35382=9
    omega
  rintro _ ⟨i,rfl⟩
  exact Board.bounded r valid (prepared r) i

end Greedy.Mixed

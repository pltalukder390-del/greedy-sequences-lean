module

public import FollowUp.BandRepair
public import FollowUp.BandData.Periodic
public import FollowUp.BandData.Rounding

/-!
# A lower bound for consecutive-sum-free subsets of [1,N]

The coefficient is 3452551513/6270566400. The uniform error consists of
58596293/92160 for rounding and at most 363 deletions. The finite theorem
uses only natural numbers and includes N = 0.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

namespace Data

theorem table_proper : ∀ s ∈ table, Proper s :=
  fun s hs => of_decide_eq_true ((List.all_eq_true (p := fun s => decide (Proper s))
    (l := table)).mp (by decide +kernel) s hs)

theorem table_ordered : Ordered table := by decide +kernel

theorem suitable : Suitable table := ⟨table_proper,table_ordered,clean⟩

theorem losses : budget 1 table = 306 ∧ budget 2 table = 37 ∧ budget 3 table = 10 := by
  decide +kernel

theorem repair_cost : repairCost table = 363 := by
  rw [repairCost,losses.1,losses.2.1,losses.2.2]

theorem raw_card (N : ℕ) :
    3452551513*N ≤ 6270566400*(pool N table).card + 3986891775720 := by
  have h := lower N
  rw [pool_card table_proper table_ordered]
  unfold scale denom at h
  omega

end Data

/-- Explicit finite result, with the two types of error combined exactly. -/
theorem consecutive_lower (N : ℕ) :
    ∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧
      3452551513*N ≤ 6270566400*A.card + 6263107378920 := by
  obtain ⟨A,sub,good,bound⟩ := Data.suitable.repair N
  have h := Data.lower N
  rw [Data.repair_cost] at bound
  unfold scale denom at h
  exact ⟨A,sub,good,by omega⟩

/-- In particular the error is strictly below 999. -/
theorem consecutive_999 (N : ℕ) :
    ∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧
      3452551513*N < 6270566400*(A.card + 999) := by
  obtain ⟨A,sub,good,bound⟩ := consecutive_lower N
  exact ⟨A,sub,good,by omega⟩

/-- The difference from 1380992183/2508226560 is 142111/12541132800. -/
theorem gain : 2*3452551513 = 5*1380992183 + (142111 : ℕ) ∧
    2*6270566400 = 5*(2508226560 : ℕ) := by decide +kernel

end Greedy.Bands

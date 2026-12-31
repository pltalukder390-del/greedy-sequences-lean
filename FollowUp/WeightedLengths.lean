module

public import FollowUp.WeightedTheorem

/-!
# Two arbitrary distinct lengths, both at least three
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Successive Finset
open Thirds (score)

variable {r s i : ℕ} {a : ℕ → ℤ}

theorem full_score (hr : 0 < r) (v : ℕ → ℤ) :
    score (consecutive r) v=∑ j ∈ range r, v j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp [consecutive,score,sum_range_succ]

theorem full_mono (hr : 0 < r) (rs : r ≤ s) (v : ℕ → ℤ) (pos : ∀ i, 0 ≤ v i) :
    score (consecutive r) v ≤ score (consecutive s) v := by
  rw [full_score hr,full_score (hr.trans_le rs)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono rs) (fun i _ _ => pos i)

theorem full_moment (hr : 3 ≤ r) : 2 < moment (consecutive r) := by
  have v := full_mono (show 0 < 3 by decide) hr (fun i => (i:ℤ)) Int.natCast_nonneg
  exact lt_of_lt_of_le (by decide) v

theorem full_origin (hr : 3 ≤ r) (rs : r < s) :
    origin (consecutive r) + 3 < origin (consecutive s) := by
  have v := full_mono (show 0 < r+1 by omega) (show r+1 ≤ s by omega)
    (fun i : ℕ => i+1) (by intro i; omega)
  have eq : origin (consecutive (r+1)) = origin (consecutive r) + (r+1:ℤ) := by
    rw [origin,origin,full_score (by omega),full_score (by omega),sum_range_succ]
  change origin (consecutive (r+1)) ≤ origin (consecutive s) at v
  omega

theorem lengths_test (hr : 3 ≤ r) (rs : r < s) : Test (consecutive r) (consecutive s) := by
  refine ⟨is_rule (by omega),is_rule (by omega),by exact Int.zero_lt_one,?_,full_moment hr,?_,?_⟩
  · rw [slope (by omega)]
    change 2*1 < (r:ℤ)
    omega
  · have v := full_origin hr rs
    change 2*max (1:ℤ) 1 < _
    omega
  intro k
  exact full_mono (by omega) rs.le _ (by intro i; split <;> omega)

theorem lengths (hr : 3 ≤ r) (rs : r < s)
    (h : Run (consecutive r) (consecutive s) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) :=
  nonperiodic (lengths_test hr rs) h

theorem distinct_lengths (hr : 3 ≤ r) (hs : 3 ≤ s) (diff : r ≠ s)
    (h : Run (consecutive r) (consecutive s) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact lengths hr lt h
  exact lengths hs gt h.swap

end Greedy.Weighted

module

public import FollowUp.StrideFour
public import FollowUp.StrideSquare
public import FollowUp.StrideCompare

/-!
# An unbounded family of heights separating two sufficient conditions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def sequenceRule (m : ℕ) := four ((m:ℤ)^2) (↑(2*m)+1)

variable {m : ℕ} {F : Form}

theorem exceptional (hm : 4≤m) : Focus (sequenceRule m) 1 (2*m) :=
  four_focus (sq_nonneg _) (by omega)

theorem short_proof (hm : 4≤m) : Certificate (sequenceRule m) 1 (2*m) 1 (2*m) := by
  apply one_fee (by omega)
  push_cast
  nlinarith [sq_nonneg (m:ℤ)]

theorem earlier_fails (hm : 4≤m) : margin (sequenceRule m) (1/3)<0 := by
  have nn : (0:ℝ)≤2*m+1 := by positivity
  have lo : (4:ℝ)≤m := by exact_mod_cast hm
  norm_num [sequenceRule,margin,four,env,pref,sum_range_succ,
    max_eq_left nn,max_eq_right (neg_nonpos.mpr (sq_nonneg (m:ℝ)))]
  linarith

theorem family (hm : 4≤m) (fp : Positive F) :
    (∃! a, (sequenceRule m).Run a ∧ PeriodicGaps a) ∧
    (∃! a, Run F (sequenceRule m) a) ∧
    ∃ G : ℤ, ∀ a, Run F (sequenceRule m) a → ∀ i, diff a i≤G :=
  combined fp (four_unit _ _) (exceptional hm) (by simp [sequenceRule,four])
    (pass_of_certificate (exceptional hm) (short_proof hm))

end Greedy.Mixed.Stride

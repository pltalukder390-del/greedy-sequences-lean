module

public import FollowUp.StrideGreedy

/-!
# A square test using just the cost at twice the exceptional lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {Q : Form} {s N : ℕ}

theorem square (f : Focus Q s N) (z : 0<Q.last)
    (b : (N:ℤ)^2≤4*Q.last*fee Q s 0) : Pass Q s N := by
  intro t ht hu
  have zr : 0<(Q.last:ℝ) := by exact_mod_cast z
  have wide := f.pos.trans f.short
  rcases eq_or_lt_of_le ht with rfl|p
  · have h := poly_nn f Q.d le_rfl
    rw [profile,reduced]
    simp
    linarith
  have e : (N:ℝ)^2≤4*Q.last*(fee Q s 0:ℝ) := by exact_mod_cast b
  have u : (fee Q s 0:ℝ)*t^2 ≤ poly Q s Q.d t := by
    exact single_le_sum (f:=fun j => (fee Q s j:ℝ)*t^(j+2))
      (fun j _ => mul_nonneg (by exact_mod_cast f.fee_nonneg j) (pow_nonneg ht _))
      (mem_range.mpr wide)
  have nonneg : 0≤reduced Q s N Q.d t := by
    apply le_of_mul_le_mul_left _ (show 0<4*(Q.last:ℝ) by positivity)
    rw [reduced]
    linarith [sq_nonneg (2*(Q.last:ℝ)-N*t),mul_le_mul_of_nonneg_right e (sq_nonneg t),
      mul_le_mul_of_nonneg_left u zr.le]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) nonneg) (pow_pos p _)

end Greedy.Mixed.Stride

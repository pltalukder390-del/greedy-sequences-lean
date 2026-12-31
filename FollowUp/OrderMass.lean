module

public import FollowUp.OrderGrid

/-!
# A quadratic sufficient condition on total positive prefix mass
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

def over (Q : Form) := max (mass Q-Q.last-1) 0

theorem linear (Q : Form) {t : ℝ} (ht : 0≤t) (hu : t≤1) :
    env Q t (Q.d-1)≤t*(mass Q:ℝ) := by
  have e (m : ℕ) : env Q 0 m=0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [env,ih]
  have h := (growth Q le_rfl ht hu (Q.d-1)).2
  rw [e,sub_zero,sub_zero] at h
  exact h

theorem quadratic {Q : Form} (z : 0<Q.last) (small : (over Q)^2<4*Q.last) :
    Criterion Q (8*(Q.last.toNat+1)) := by
  refine ⟨by positivity,?_⟩
  intro t ht hu
  have b : (mass Q:ℝ)-Q.last-1≤over Q := by
    exact_mod_cast (show mass Q-Q.last-1≤over Q from le_max_left _ _)
  have c : (1:ℝ)≤4*Q.last-(over Q:ℝ)^2 := by
    exact_mod_cast (show 1≤4*Q.last-(over Q)^2 by omega)
  have a : (1-t)^2+(Q.last:ℝ)*t^2-(over Q:ℝ)*t*(1-t)≤margin Q t := by
    unfold margin
    linarith [mul_le_mul_of_nonneg_right (linear Q ht hu) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right b (mul_nonneg ht (sub_nonneg.mpr hu))]
  have hz : (0:ℝ)<Q.last := by exact_mod_cast z
  have eq : (Q.last.toNat:ℝ)=Q.last := by exact_mod_cast Int.toNat_of_nonneg z.le
  push_cast
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left a (show 0≤(Q.last:ℝ)+1 by positivity),
    sq_nonneg (2*(Q.last:ℝ)*t-(over Q:ℝ)*(1-t)),
    sq_nonneg (2*(1-t)-(over Q:ℝ)*t),
    mul_le_mul_of_nonneg_right c (add_nonneg (sq_nonneg t) (sq_nonneg (1-t))),
    sq_nonneg (2*t-1)]

end Greedy.Mixed.Ordered

module

public import FollowUp.StrideGreedy

/-!
# Comparison with the ordered prefix majorant
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {Q : Form} {s N : ℕ} {r : ℝ}

theorem increasing (Q : Form) {t : ℝ} (ht : 0≤t) : Monotone (env Q t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [env]
  exact le_add_of_nonneg_right (mul_nonneg ht (le_max_right _ _))

theorem keep (Q : Form) (hu : r≤1) {i j : ℕ} (h : i<j) :
    r*env Q (1-r) (Q.d-1-j)+(1-r)*coef Q j ≤ env Q (1-r) (Q.d-1-i) := by
  have ht := sub_nonneg.mpr hu
  by_cases low : j<Q.d
  · have v := increasing Q ht (show Q.d-1-j+1≤Q.d-1-i by omega)
    rw [env_step _ ht,sub_sub_cancel] at v
    rw [coef,ite_eq_left low]
    exact (le_max_right _ _).trans v
  rw [coef,ite_eq_right low,show Q.d-1-j=0 by omega,env]
  simpa using env_nonneg ht Q (Q.d-1-i)

def partValue (Q : Form) (s N m : ℕ) (r : ℝ) :=
  (1-r)*reduced Q s N m r+r^(m+2)

theorem part_succ (Q : Form) (s N m : ℕ) (r : ℝ) :
    partValue Q s N (m+1) r=partValue Q s N m r-
      (1-r)*(coef Q (s*(m+2)):ℝ)*r^(m+2) := by
  unfold partValue reduced poly
  rw [sum_range_succ,fee,show m+1+2=m+2+1 by omega,pow_succ r (m+2)]
  push_cast
  ring

theorem partial_comparison (f : Focus Q s N) (hr : 0≤r) (hu : r≤1) (m : ℕ) :
    margin Q (1-r)+r^(m+2)*env Q (1-r) (Q.d-1-s*(m+1)) ≤ partValue Q s N m r := by
  induction m with
  | zero =>
    have h := keep Q hu f.pos
    rw [f.main,Nat.sub_zero] at h
    push_cast at h
    simp only [margin,partValue,reduced,poly,sum_range_zero,sub_sub_cancel,Nat.zero_add,mul_one]
    linarith [mul_le_mul_of_nonneg_left h hr]
  | succ m ih =>
    have l : s*(m+1)<s*(m+2) := Nat.mul_lt_mul_of_pos_left (by omega) f.pos
    have h := mul_le_mul_of_nonneg_left (keep Q hu l) (pow_nonneg hr (m+2))
    rw [part_succ,show m+1+2=m+2+1 by omega,pow_succ r (m+2)]
    linarith

theorem dominates (f : Focus Q s N) (hr : 0≤r) (hu : r≤1) :
    margin Q (1-r) ≤ profile Q s N r :=
  (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr _)
    (env_nonneg (sub_nonneg.mpr hu) _ _))).trans (partial_comparison f hr hu Q.d)

theorem stronger (f : Focus Q s N) {D : ℕ} (c : Criterion Q D) :
    PositiveProfile Q s N D := by
  refine ⟨c.pos,?_⟩
  intro r hr hu
  exact (c.gap _ (sub_nonneg.mpr hu) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (dominates f hr hu) (by positivity))

end Greedy.Mixed.Stride

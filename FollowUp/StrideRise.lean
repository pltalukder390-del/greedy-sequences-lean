module

public import FollowUp.StrideRatio

/-!
# Lifting the guaranteed ratio by one mesh interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {Q : Form} {a : ℕ → ℤ} {s N T A q i l n : ℕ} {H : ℤ}

theorem step_bound (h : Zone Q a s N T l n H) (c : Certificate Q s N T A)
    (hq : q≤A) (hi : i≤n) (far : l+depth Q s T≤i)
    (sub : poly Q s T ((q:ℝ)/A)*(diff a i:ℝ) ≤ (charges Q s T a i:ℝ)+
      (loss Q s T:ℝ)*((err Q s T q:ℝ)*H)) :
    (((q:ℝ)+1)/A)*(diff a i:ℝ) ≤ (diff a (i-s):ℝ)+(err Q s T (q+1):ℝ)*H := by
  have a0 : 0<(A:ℝ) := by exact_mod_cast c.pos
  have nr : (1:ℝ)≤N := by exact_mod_cast (show 1≤N from h.focus.gain)
  have hh : (0:ℝ) < H := by exact_mod_cast h.pos
  have gi := diff_pos h.inc i
  have earlier := diff_pos h.inc (i-s)
  have ge : (4:ℝ)≤err Q s T (q+1) := by exact_mod_cast err_ge h.focus h.z T (q+1)
  have ee := mul_le_mul_of_nonneg_right ge hh.le
  by_cases big : H+H≤diff a i
  · have v : (Q.last:ℝ)*diff a i + (charges Q s T a i:ℝ) <
        (N:ℝ)*diff a (i-s) + (Q.last:ℝ)*H := by exact_mod_cast h.force i far hi big
    have u := mul_le_mul_of_nonneg_right (c.bound q hq) gi.le
    have r : (err Q s T (q+1):ℝ) = 4+((Q.last:ℝ)+(loss Q s T:ℝ)*err Q s T q) := by
      rw [err]
      push_cast
      rfl
    have w := mul_le_mul_of_nonneg_right nr
      (show 0≤(err Q s T (q+1):ℝ)*H by linarith)
    apply le_of_mul_le_mul_left _ (show 0<(N:ℝ) by positivity)
    linarith [congrArg (fun x : ℝ => x*(H:ℝ)) r]
  have tiny : (diff a i:ℝ)≤(H:ℝ)+H := by exact_mod_cast (le_of_not_ge big)
  have lift : ((q:ℝ)+1)/A ≤ 2 := by
    rw [div_le_iff₀ a0]
    exact_mod_cast (show q+1≤2*A by have := c.pos; omega)
  linarith [mul_le_mul_of_nonneg_right lift gi.le]

theorem lift_ratio (h : Zone Q a s N T l n H) (c : Certificate Q s N T A)
    (q : ℕ) (hq : q≤A+1) (hi : i≤n) (far : l+depth Q s T*q≤i) :
    ((q:ℝ)/A)*(diff a i:ℝ) ≤ (diff a (i-s):ℝ)+(err Q s T q:ℝ)*H := by
  have hh : (0:ℝ)<H := by exact_mod_cast h.pos
  induction q generalizing i with
  | zero =>
    have := diff_pos h.inc (i-s)
    norm_num [err]
    linarith
  | succ q ih =>
    have aq : q≤A := by omega
    have a0 : 0<(A:ℝ) := by exact_mod_cast c.pos
    have hu : (q:ℝ)/A ≤ 1 := by rw [div_le_iff₀ a0,one_mul]; exact_mod_cast aq
    have ee : 0≤(err Q s T q:ℝ)*H := by
      have e : (4:ℝ)≤err Q s T q := by exact_mod_cast err_ge h.focus h.z T q
      positivity
    rw [Nat.mul_succ] at far
    rw [Nat.cast_succ]
    apply step_bound h c aq hi (by omega)
    apply aggregate (l:=l+depth Q s T*q) h.focus (by positivity) hu ee
    · intro j hj lj
      exact ih (by omega) (lj.trans hi) hj
    unfold depth at *
    omega

theorem wins (h : Zone Q a s N T l n H) (c : Certificate Q s N T A)
    (far : l+depth Q s T*(A+1)≤n) (large : (A:ℤ)*err Q s T (A+1)*H<diff a n) :
    diff a n < diff a (n-s) := by
  have v := lift_ratio h c (A+1) le_rfl le_rfl far
  have u : (A:ℝ)*err Q s T (A+1)*H<(diff a n:ℝ) := by exact_mod_cast large
  have a0 : 0<(A:ℝ) := by exact_mod_cast c.pos
  rw [Nat.cast_succ,div_mul_eq_mul_div,div_le_iff₀ a0] at v
  have b : (diff a n:ℝ)<diff a (n-s) := by
    apply lt_of_mul_lt_mul_left _ a0.le
    linarith
  exact_mod_cast b

end Greedy.Mixed.Stride

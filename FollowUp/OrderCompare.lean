module

public import FollowUp.OrderBound

/-!
# Coverage of the excess prefix bound
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

def excess (Q : Form) (m : ℕ) := ∑ j ∈ range m, max (pref Q j-1) 0

theorem nonneg (Q : Form) (m : ℕ) : 0≤excess Q m :=
  sum_nonneg fun _ _ => le_max_right _ _

variable {Q : Form} {t : ℝ}

theorem env_step (Q : Form) (ht : 0≤t) (m : ℕ) :
    env Q t (m+1)=max (env Q t m) ((1-t)*env Q t m+t*(pref Q m:ℝ)) := by
  rw [env,mul_max_of_nonneg _ _ ht,add_max,mul_zero,add_zero,max_comm]
  congr 1
  ring

theorem env_excess (Q : Form) (ht : 0≤t) (hu : t≤1) (m : ℕ) :
    env Q t m≤1-(1-t)^m+t*(excess Q m:ℝ) := by
  induction m with
  | zero => simp [env,excess]
  | succ m ih =>
    have e : excess Q (m+1)=excess Q m+max (pref Q m-1) 0 := sum_range_succ _ _
    rw [env_step _ ht,e,pow_succ]
    push_cast
    have v := mul_nonneg ht (le_max_right ((pref Q m:ℝ)-1) 0)
    have w := mul_nonneg ht (pow_nonneg (sub_nonneg.mpr hu) m)
    refine max_le (by linarith) ?_
    have h : (0:ℝ)≤excess Q m := by exact_mod_cast nonneg Q m
    have add := mul_le_mul_of_nonneg_left (le_max_left ((pref Q m:ℝ)-1) 0) ht
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu),
      mul_nonneg (sq_nonneg t) h]

theorem lower (wide : 0<Q.d) (small : excess Q (Q.d-1)≤Q.last)
    (ht : 0≤t) (hu : t≤1) :
    (Q.last:ℝ)*t^2+(1-t)^Q.d≤margin Q t := by
  have e := env_excess Q ht hu (Q.d-1)
  have u : (excess Q (Q.d-1):ℝ)≤Q.last := by exact_mod_cast small
  have b : env Q t (Q.d-1)≤1-(1-t)^(Q.d-1)+t*Q.last := by
    linarith [mul_le_mul_of_nonneg_left u ht]
  have v : (1-t)^Q.d=(1-t)^(Q.d-1)*(1-t) := by
    rw [← pow_succ,show Q.d-1+1=Q.d by omega]
  unfold margin
  linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hu)]

theorem covers (wide : 0<Q.d) (z : 0<Q.last)
    (small : excess Q (Q.d-1)≤Q.last) : Criterion Q (max 4 (2^Q.d)) := by
  refine ⟨by omega,?_⟩
  intro t ht hu
  have h := lower wide small ht hu
  have hz : (1:ℝ)≤Q.last := by exact_mod_cast (show 1≤Q.last by omega)
  have pre : t^2≤(Q.last:ℝ)*t^2 := le_mul_of_one_le_left (sq_nonneg _) hz
  have post := pow_nonneg (sub_nonneg.mpr hu) Q.d
  have hn : 0≤margin Q t := by linarith [sq_nonneg t]
  push_cast
  rcases le_total (1/2:ℝ) t with big|little
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    nlinarith [sq_nonneg (t-1/2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  have u : 1≤2*(1-t) := by linarith
  have v := one_le_pow₀ u (n:=Q.d)
  rw [mul_pow] at v
  exact v.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg t]) (by positivity))

end Greedy.Mixed.Ordered

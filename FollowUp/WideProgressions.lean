module

public import FollowUp.WideLimits

/-!
# A complete classification of means on positive-step arithmetic progressions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

open Local Filter Topology

theorem realDelta (a b : ℕ) : |(a:ℝ)-b|=(delta a b:ℝ) := by
  unfold delta
  cases le_total a b with
  | inl t =>
    rw [Nat.sub_eq_zero_of_le t,zero_add,Nat.cast_sub t,abs_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr t)),neg_sub]
  | inr t =>
    rw [Nat.sub_eq_zero_of_le t,add_zero,Nat.cast_sub t,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr t))]

theorem converges {f : ℕ → Bool} {p : ℕ} (u : Patches.Uniform (error f p 26)) :
    Tendsto (average f) atTop (𝓝 ((p:ℝ)/26)) := by
  refine Metric.tendsto_nhds.mpr (fun ε e => ?_)
  obtain ⟨K,t⟩ := exists_nat_gt (1/ε)
  have upper : 1<(K:ℝ)*ε := (div_lt_iff₀ e).mp t
  have pos : (0:ℝ)<K := by have := div_pos (one_pos (α:=ℝ)) e; exact this.trans t
  obtain ⟨N,g⟩ := u K
  filter_upwards [eventually_ge_atTop (N+1)] with n l
  have m : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h : (K:ℝ)*(error f p 26 0 n:ℝ)≤n := by exact_mod_cast g 0 n (by omega)
  rw [error,←realDelta] at h
  push_cast at h
  have b := mul_lt_mul_of_pos_right upper m
  rw [Real.dist_eq,average,show (total f 0 n:ℝ)/n-(p:ℝ)/26=
      (26*(total f 0 n:ℝ)-p*n)/(26*n) by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ)<26*n)]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<26*n)).mpr
  apply (mul_lt_mul_iff_right₀ pos).mp
  linarith only [b,h,m]

/-- The step d is positive. When 13 does not divide it, the density
is 11/26 for odd d, and either 6/13 or 5/13 for even d according to
the parity of the starting point. All other cases diverge. -/
theorem progressions {a : ℕ → ℤ} {f : ℕ → Bool}
    (h : Run plus backward a) (v : Represents f a) (b d : ℕ) (p : 0<d) :
    ((∃ x : ℝ, Tendsto (average (sample f b d)) atTop (𝓝 x)) ↔ ¬13∣d) ∧
    (¬13∣d → Tendsto (average (sample f b d)) atTop (𝓝 ((mass b d:ℝ)/26)) ∧
      SameFrequencies (sample f b d) (sample pattern b d) 26) ∧
    (13∣d → Irregular.Plateaux (sample f b d)) := by
  rw [canonical h v,Nat.dvd_iff_mod_eq_zero]
  refine ⟨⟨fun ex t => Irregular.no_limit (Irregular.plateaux p t b) ex,
    fun t => ⟨_,converges (sampled_density t b)⟩⟩,?_,fun t => Irregular.plateaux p t b⟩
  exact fun t => ⟨converges (sampled_density t b),sampled_frequencies t b⟩

end Greedy.DyadicPair

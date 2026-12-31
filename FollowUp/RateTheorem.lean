module

public import FollowUp.RateLog
public import FollowUp.BandTheorem

/-!
# A quantitative density limit for consecutive-sum-free subsets of initial intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

open Real Filter Topology Asymptotics

/-- Natural logarithms. The threshold here is exactly 2^3200. -/
theorem explicit_rate {l : ℝ} (hl : Tendsto density atTop (𝓝 l))
    {N : ℕ} (h : cutoff 2 ≤ N) :
    |density N - l| ≤ 12000 * (log (log N)^3 / log N) := by
  obtain ⟨n,hn,bn,bt⟩ := cutoff_bracket h
  have lo := log_lower hn bn
  have hi := log_upper hn bn bt
  have pos : 0 < log N := lt_of_lt_of_le (by positivity) lo
  apply (enclosure hl hn bn).trans
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) pos).mpr
  linarith only [hi]

theorem bigO_rate {l : ℝ} (hl : Tendsto density atTop (𝓝 l)) :
    (fun N => density N - l) =O[atTop] (fun N : ℕ => log (log N)^3 / log N) := by
  apply IsBigO.of_bound 12000
  apply (eventually_ge_atTop (cutoff 2)).mono
  intro N h
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (explicit_rate hl h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem lower_optimum (N : ℕ) :
    3452551513*N ≤ 6270566400*optimum N + 6263107378920 := by
  obtain ⟨A,s,h,d⟩ := consecutive_lower N
  exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_optimum s h)) _)

theorem limit_lower {l : ℝ} (hl : Tendsto density atTop (𝓝 l)) :
    3452551513/6270566400 ≤ l := by
  have v : Tendsto (fun N : ℕ => (6263107378920:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (hl.const_mul 6270566400).add v
  have bound : 3452551513 ≤ 6270566400*l + 0 := by
    apply ge_of_tendsto t
    apply (eventually_ge_atTop (1:ℕ)).mono
    intro N h
    have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N from h)
    have d : (3452551513:ℝ)*N ≤ 6270566400*optimum N + 6263107378920 := by
      exact_mod_cast lower_optimum N
    dsimp [density]
    field_simp
    linarith only [d]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6270566400)]
  linarith only [bound]

/-- The limiting value is not specified exactly. -/
theorem quantitative_limit : ∃ l : ℝ, 3452551513/6270566400 ≤ l ∧
    Tendsto density atTop (𝓝 l) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ N, 2^(100*n^3*2^n) ≤ N → |density N - l| ≤ 15/2^n) ∧
    (fun N => density N - l) =O[atTop] (fun N : ℕ => log (log N)^3 / log N) := by
  obtain ⟨l,h,a⟩ := approximations
  exact ⟨l,limit_lower h,h,a,bigO_rate h⟩

end Greedy.Rates

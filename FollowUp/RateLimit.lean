module

public import FollowUp.RateMaximum
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Convergence and rational enclosures of the extremal density
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

open Filter Topology

noncomputable def density (N : ℕ) : ℝ := (optimum N : ℝ)/N

theorem density_sub {n N M : ℕ} (hn : 2 ≤ n) (bn : cutoff n ≤ N) (bm : cutoff n ≤ M) :
    density N - density M ≤ 15/2^n := by
  have pn : (0:ℝ) < N := by exact_mod_cast (cutoff_pos n).trans_le bn
  have pm : (0:ℝ) < M := by exact_mod_cast (cutoff_pos n).trans_le bm
  have cmp : (2:ℝ)^n*M*optimum N ≤ 2^n*N*optimum M + 15*N*M := by
    exact_mod_cast modulus hn bn bm
  unfold density
  field_simp
  linarith only [cmp]

theorem density_dist {n N M : ℕ} (hn : 2 ≤ n) (bn : cutoff n ≤ N) (bm : cutoff n ≤ M) :
    dist (density N) (density M) ≤ 15/2^n := by
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨density_sub hn bn bm, density_sub hn bm bn⟩

theorem density_cauchy : CauchySeq density := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (15/ε)
  let n := m+2
  have hk : m < 2^n := lt_trans (by dsimp [n];omega : m < n) Nat.lt_two_pow_self
  have k : (m:ℝ) < 2^n := by exact_mod_cast hk
  have small : 15/(2:ℝ)^n < ε := (div_lt_comm₀ (by positivity) he).mpr (hm.trans k)
  exact ⟨cutoff n,fun _ bn _ bm => (density_dist (by dsimp [n];omega) bn bm).trans_lt small⟩

theorem density_limit : ∃ l : ℝ, Tendsto density atTop (𝓝 l) :=
  cauchySeq_tendsto_of_complete density_cauchy

theorem enclosure {l : ℝ} (hl : Tendsto density atTop (𝓝 l)) {n N : ℕ}
    (hn : 2 ≤ n) (bn : cutoff n ≤ N) : |density N - l| ≤ 15/2^n := by
  rw [← Real.dist_eq]
  exact le_of_tendsto (tendsto_const_nhds.dist hl)
    ((eventually_ge_atTop (cutoff n)).mono fun _ bm => density_dist hn bn bm)

theorem approximations : ∃ l : ℝ, Tendsto density atTop (𝓝 l) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ N, cutoff n ≤ N → |density N - l| ≤ 15/2^n := by
  obtain ⟨l,h⟩ := density_limit
  exact ⟨l,h,fun _ hn _ bn => enclosure h hn bn⟩

end Greedy.Rates

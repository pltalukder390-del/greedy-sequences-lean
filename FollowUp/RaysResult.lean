module

public import FollowUp.RaysOrbit
public import FollowUp.RaysRate
public import FollowUp.RaysPositive

/-!
# Binary words at variable starts and local oscillation of the limit profile
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

theorem family {L : ℕ} (h : 5≤L) :
    ∃! a, Run (P L h) Q a ∧
      (∀ m N, Covers L a N (11*(10*L)^2*required L m) m) ∧
      (∀ m N W, Covers L a N W m → required L m≤(10*L)^(loss L+1)*W) ∧
      (∀ n : ℕ, 1≤n → ∀ i j : ℕ, i<j → ∃ k, digit L a n (i+k)≠digit L a n (j+k)) ∧
      (∀ x : ℝ, 0≤x → Tendsto (sample L a x) atTop (𝓝 (profile L a x))) ∧
      (∀ x : ℝ, 0<x → 0<profile L a x) ∧
      ContinuousOn (profile L a) (Set.Ici 0) ∧
      (∀ x : ℝ, 0≤x → ∀ k : ℕ, ∃ y z : ℝ, x≤y ∧ y-x≤mesh L k ∧ x≤z ∧ z-x≤mesh L k ∧
        (2/3:ℝ)^k*13≤profile L a y-profile L a z) ∧
      (∀ x : ℝ, 0≤x → ∀ k : ℕ, ∀ y : ℝ, x≤y → y-x≤mesh L k →
        |profile L a y-profile L a x|≤(2/3:ℝ)^k*(2*budget L+100*L)) ∧
      (∀ x : ℝ, 0≤x → ∀ c : ℝ, ¬Tendsto
        (fun y => (profile L a y-profile L a x)/(y-x)) (𝓝[>] x) (𝓝 c)) := by
  obtain ⟨a,r,e⟩ := exists_unique h
  refine ⟨a,⟨r,uniform_cover r,fun _ _ _ => no_short_cover r,
    fun _ p _ _ l => distinct_tails r p l,fun _ p => converges r p,
    fun _ p => limit_positive r p,continuous_profile r,fun _ p k => local_lower r p k,
    fun _ p _ _ l d => local_upper r p l d,fun _ p c => no_right_derivative r p c⟩,
    fun b u => e b u.1⟩

end Greedy.Switch.Rays

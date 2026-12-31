module

public import FollowUp.RaysUnit

/-!
# Continuous profiles with two-sided oscillation on all translated scales
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {x y : ℝ}

noncomputable def mesh (L k : ℕ) : ℝ := 1/(↑(10*L:ℕ):ℝ)^k

theorem scale_pos (h : 5≤L) (k : ℕ) : 0<(↑(10*L:ℕ):ℝ)^k := by
  have : 0<10*L := by omega
  positivity

theorem mesh_pos (h : 5≤L) (k : ℕ) : 0<mesh L k := one_div_pos.mpr (scale_pos h k)

variable (r : Run (P L h) Q a)
include r

theorem local_upper (p : 0≤x) (xy : x≤y) (d : y-x≤mesh L k) :
    |profile L a y-profile L a x|≤(2/3:ℝ)^k*(2*budget L+100*L) := by
  let c := (↑(10*L:ℕ):ℝ)^k
  have b : 0<c := scale_pos h k
  have u := mul_le_mul_of_nonneg_left xy b.le
  have t := (le_div_iff₀ b).mp d
  have v := unit_upper r (mul_nonneg b.le p) u (by linarith only [t])
  rw [← limit_scale r (p.trans xy) k,← limit_scale r p k,← mul_sub,abs_mul,
    abs_of_nonneg (show (0:ℝ)≤(2/3)^k by positivity)]
  exact mul_le_mul_of_nonneg_left v (by positivity)

theorem local_lower (p : 0≤x) (k : ℕ) :
    ∃ y z : ℝ, x≤y ∧ y-x≤mesh L k ∧ x≤z ∧ z-x≤mesh L k ∧
      (2/3:ℝ)^k*13≤profile L a y-profile L a z := by
  let c := (↑(10*L:ℕ):ℝ)^k
  have b : 0<c := scale_pos h k
  obtain ⟨u,v,lu,hu,lv,hv,e⟩ := unit_lower r (mul_nonneg b.le p)
  have loc (z : ℝ) (zl : c*x≤z) (zh : z≤c*x+1) : x≤z/c ∧ z/c-x≤mesh L k := by
    constructor
    · rw [le_div_iff₀ b,mul_comm]; exact zl
    apply (le_div_iff₀ b).mpr
    rw [sub_mul,div_mul_cancel₀ _ b.ne']
    linarith only [zh]
  obtain ⟨l,u'⟩ := loc u lu hu
  obtain ⟨m,v'⟩ := loc v lv hv
  refine ⟨u/c,v/c,l,u',m,v',?_⟩
  rw [← limit_scale r (p.trans l) k,← limit_scale r (p.trans m) k]
  rw [mul_div_cancel₀ u b.ne',mul_div_cancel₀ v b.ne',← mul_sub]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem continuous_profile : ContinuousOn (profile L a) (Set.Ici 0) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨k,w⟩ := ratio_small (2*budget L+100*L) he
  refine ⟨mesh L k,mesh_pos h k,fun y hy d => ?_⟩
  rw [Real.dist_eq] at d ⊢
  rcases le_total x y with f|f
  · exact (local_upper r hx f (le_trans (le_abs_self _) d.le)).trans_lt w
  rw [abs_sub_comm] at d ⊢
  exact (local_upper r hy f (le_trans (le_abs_self _) d.le)).trans_lt w

end Greedy.Switch.Rays

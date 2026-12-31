module

public import FollowUp.SpliceCluster

/-!
# Linear and sublinear upper functions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter Topology

variable {c : ℝ}

theorem linear_envelope (p : 0 < c) (l : c ≤ 1/3) :
    Envelope (fun n => c * peak n) := by
  constructor
  · exact peak_top.const_mul_atTop p
  · exact fun _ _ h => mul_le_mul_of_nonneg_left (peak_mono h) p.le
  · intro a b h
    dsimp
    have q : 0 ≤ 1-3*c := by linarith only [l]
    linarith only [mul_le_mul_of_nonneg_left (peak_mono h) q]
  · intro n
    have q : 3*c ≤ 1 := by linarith only [l]
    linarith only [mul_le_mul_of_nonneg_right q (peak_nonneg n)]

noncomputable def rootPeak (n : ℕ) := Real.sqrt (peak n+1)
noncomputable def slow (n : ℕ) := (rootPeak n-1)/3

theorem rootPeak_sq (n : ℕ) : rootPeak n ^ 2 = peak n + 1 :=
  Real.sq_sqrt (by linarith only [peak_nonneg n])

theorem rootPeak_one (n : ℕ) : 1 ≤ rootPeak n := by
  have h : 1 ≤ peak n + 1 := by linarith only [peak_nonneg n]
  exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt h)

theorem rootPeak_top : Tendsto rootPeak atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 peak_top)

theorem slow_envelope : Envelope slow := by
  have mon : Monotone rootPeak := fun _ _ h => Real.sqrt_le_sqrt (add_le_add_left (peak_mono h) _)
  constructor
  · apply Tendsto.atTop_div_const (by norm_num : (0:ℝ)<3)
    simpa only [slow,sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) rootPeak_top
  · intro a b h
    unfold slow
    linarith only [mon h]
  · intro a b h
    dsimp [slow]
    have l : 0 ≤ rootPeak b - rootPeak a := sub_nonneg.mpr (mon h)
    have r : 0 ≤ rootPeak b + rootPeak a - 1 := by
      linarith only [rootPeak_one a,rootPeak_one b]
    nlinarith only [mul_nonneg l r,rootPeak_sq a,rootPeak_sq b]
  · intro n
    unfold slow
    nlinarith only [rootPeak_sq n,rootPeak_one n,sq_nonneg (rootPeak n-1)]

theorem slow_fraction : Tendsto (fun n => slow n / peak n) atTop (𝓝 0) := by
  have h := (tendsto_atTop_add_const_right atTop 1 rootPeak_top).const_mul_atTop
    (by norm_num : (0:ℝ)<3)
  apply (h.const_div_atTop 1).congr'
  filter_upwards [peak_top.eventually (eventually_gt_atTop 0)] with n p
  change 1/(3*(rootPeak n+1)) = slow n / peak n
  unfold slow
  have q : 0 < rootPeak n + 1 := by linarith only [rootPeak_one n]
  field_simp
  nlinarith only [rootPeak_sq n]

theorem scale_exists (p : 0 ≤ c) (l : c ≤ 1/3) :
    ∃ W, Envelope W ∧ Tendsto (fun j => W j / peak j) atTop (𝓝 c) := by
  rcases p.eq_or_lt with e|s
  · rw [← e]
    exact ⟨slow,slow_envelope,slow_fraction⟩
  refine ⟨_,linear_envelope s l,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [peak_top.eventually (eventually_gt_atTop 0)] with j h
  exact (mul_div_cancel_right₀ c h.ne').symm

end Greedy.Splice

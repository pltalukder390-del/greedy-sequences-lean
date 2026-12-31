module

public import FollowUp.EndpointTests

/-!
# From integer budgets to the finite initial inequalities
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

variable {x n : ℕ} {a : Stream}

theorem regular_cost {j : ℕ} (p : 0 < j) :
    1000000000000*(j:ℝ)⁻¹ ≤ price false j := by
  have u := up_ge p
  norm_num only [unit,Nat.cast_ofNat] at u
  simp only [price,Bool.false_eq_true,false_and,ite_false,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [u]

theorem adjusted_cost {j : ℕ} (p : 0 < j) :
    1000000000000*(j:ℝ)⁻¹ - (if 72 ≤ j then 330000000000*(j:ℝ)⁻¹ else 0)
      ≤ price true j := by
  have u := up_ge p
  norm_num only [unit,Nat.cast_ofNat] at u
  by_cases h : 72 ≤ j
  · simp only [price,h,ite_true,and_self,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [u]
  · simp only [price,h,ite_false,and_false,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [u]

theorem small_estimate (tests : Small) (hf : a.Free) (px : 0 < x)
    (le : x ≤ n) (hi : n ≤ 143) (skip : ¬(x=1 ∧ n=2)) :
    10000000000 * mass a x n ≤ 6146501964 * Real.log ((n:ℝ)/x) + 10730000000 := by
  have t := (tests.2.2.1 _ (mem_Icc.mpr ⟨by omega,hi⟩) x
    (mem_Icc.mpr ⟨px,le⟩)).resolve_left skip
  have ok := search_interval (trace_free hf x n) (trace_sub a x n) t
  have u : 1000000000000 * mass a x n ≤ (allowance false x n:ℝ) := by
    rw [← trace_mass,mul_sum]
    apply le_trans _ ((Nat.cast_le (α := ℝ)).mpr ok)
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro j hj
    exact regular_cost (px.trans_le (mem_trace.mp hj).1.1)
  have l := allowance_le px le (by omega)
  change 1000000000000 * mass a x n ≤
    (↑(1073000000000 + 614650196400 * lower x n / unit : ℕ):ℝ) at u
  rw [Nat.cast_add,Nat.cast_ofNat] at u
  linarith only [u,l]

theorem high_filter (a : Stream) (x : ℕ) :
    (trace a x 143).filter (fun j => 72 ≤ j) = trace a (max x 72) 143 := by
  ext j
  simp only [mem_filter,mem_trace,max_le_iff]
  tauto

theorem adjusted_estimate (tests : Small) (hf : a.Free) (px : 0 < x) (hi : x ≤ 143) :
    10000000000 * mass a x 143 - 3300000000 * (mass a (max x 72) 143 - 1/72) ≤
      6146501964 * Real.log (144/(x:ℝ)) + 4020000000 := by
  have t := tests.2.2.2 _ (mem_Icc.mpr ⟨px,hi⟩)
  have ok := search_interval (trace_free hf x 143) (trace_sub a x 143) t
  have u : 1000000000000 * mass a x 143 - 330000000000 * mass a (max x 72) 143 ≤
      (allowance true x 143:ℝ) := by
    rw [← trace_mass,← trace_mass,← high_filter,mul_sum,mul_sum,sum_filter,← sum_sub_distrib]
    apply le_trans _ ((Nat.cast_le (α := ℝ)).mpr ok)
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro j hj
    exact adjusted_cost (px.trans_le (mem_trace.mp hj).1.1)
  have l := allowance_le (n := 144) px (by omega) le_rfl
  rw [Nat.cast_ofNat] at l
  unfold allowance at u
  simp only [ite_true,Nat.cast_add,Nat.cast_ofNat] at u
  linarith only [u,l]

end Greedy.Harmonic.EndPoint

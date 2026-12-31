module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Logarithmic averaging of prefix inequalities
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section

def weight (n : ℕ) : ℝ := (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹

def avg (X N : ℕ) (u : ℕ → ℝ) : ℝ := ∑ n ∈ Ico X N, weight n * u n

theorem weight_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ weight n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  apply sub_nonneg.mpr
  simpa only [one_div] using one_div_le_one_div_of_le p (show (n:ℝ) ≤ n+1 by linarith)

theorem weight_sum {X N : ℕ} (le : X ≤ N) :
    ∑ n ∈ Ico X N, weight n = (X:ℝ)⁻¹ - (N:ℝ)⁻¹ := by
  have h := sum_Ico_sub (fun n => - (n:ℝ)⁻¹) le
  simpa only [Nat.cast_add,Nat.cast_one,neg_sub_neg,weight] using h

theorem avg_add (X N : ℕ) (u v : ℕ → ℝ) :
    avg X N (fun n => u n + v n) = avg X N u + avg X N v := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (X N : ℕ) (u v : ℕ → ℝ) :
    avg X N (fun n => u n - v n) = avg X N u - avg X N v := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (X N : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    avg X N (fun n => c * u n) = c * avg X N u := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl (by intros; ring)

theorem avg_const {X N : ℕ} (le : X ≤ N) (c : ℝ) :
    avg X N (fun _ => c) = ((X:ℝ)⁻¹ - (N:ℝ)⁻¹) * c := by
  rw [avg,← sum_mul,weight_sum le]

theorem avg_mono {X N : ℕ} (px : 0 < X) {u v : ℕ → ℝ}
    (h : ∀ n ∈ Ico X N, u n ≤ v n) : avg X N u ≤ avg X N v := by
  apply sum_le_sum
  intro n hn
  exact mul_le_mul_of_nonneg_left (h n hn)
    (weight_nonneg (px.trans_le (mem_Ico.mp hn).1))

theorem avg_cut {X Y N : ℕ} (l : X ≤ Y) (r : Y ≤ N) (u : ℕ → ℝ) :
    avg X N u = avg X Y u + avg Y N u := by
  unfold avg
  rw [sum_Ico_eq_sub _ (l.trans r),sum_Ico_eq_sub _ l,sum_Ico_eq_sub _ r]
  ring

theorem avg_linear {X N : ℕ} (px : 0 < X) (le : X ≤ N) :
    avg X N (fun n => n) ≤ Real.log (N:ℝ) - Real.log X := by
  rw [← sum_Ico_sub (fun n : ℕ => Real.log n) le]
  apply sum_le_sum
  intro n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast px.trans_le (mem_Ico.mp hn).1
  have q := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at q
  push_cast
  apply le_trans _ q
  unfold weight
  rw [inv_div]
  apply le_of_eq
  field_simp

end

end Greedy.Harmonic

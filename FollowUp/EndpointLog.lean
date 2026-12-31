module

public import FollowUp.EndpointAbel

/-!
# Explicit upper and lower logarithm comparisons by rectangles
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section

def harmonic (x n : ℕ) := wh (fun _ => 1) x n

theorem wh_log {x n : ℕ} (px : 0 < x) (le : x ≤ n) :
    harmonic x n ≤ Real.log (n:ℝ) - Real.log x := by
  unfold harmonic wh
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have p : 0 < (n:ℝ) := by exact_mod_cast px.trans_le hn
    have u : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos u p)
    rw [Real.log_div u.ne' p.ne',inv_div] at h
    have e : 1-(n:ℝ)/↑(n+1:ℕ) = 1/↑(n+1:ℕ) := by
      push_cast
      field_simp; ring
    linarith only [h,e,ih]

theorem log_wh {x n : ℕ} (px : 0 < x) (le : x ≤ n) :
    Real.log (n:ℝ) - Real.log x ≤ ∑ i ∈ Ico x n, (1:ℝ) / i := by
  rw [← sum_Ico_sub (fun i : ℕ => Real.log i) le]
  apply sum_le_sum
  intro i hi
  have p : 0 < (i:ℝ) := by exact_mod_cast px.trans_le (mem_Ico.mp hi).1
  have u : 0 < (↑(i+1:ℕ):ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos u p)
  rw [Real.log_div u.ne' p.ne'] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  field_simp; ring

theorem wh_window {x n : ℕ} (le : x+1 ≤ n) :
    harmonic x n ≤ Real.log ((n:ℝ)/↑(x+1:ℕ)) + 1/↑(x+1:ℕ) := by
  have h := wh_log (Nat.succ_pos _) le
  have p : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos x) le
  rw [Real.log_div (by positivity) (by positivity)]
  apply le_trans _ (add_le_add_left h _)
  unfold harmonic wh
  rw [← sum_Ioc_consecutive _ (Nat.le_succ x) le]
  simp [add_comm]

theorem wh_dilate {k x : ℕ} (pk : 0 < k) (px : 0 < x) :
    harmonic x (k*x) ≤ Real.log k := by
  have u := wh_log px (Nat.le_mul_of_pos_left x pk)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_sub_cancel_right] at u
  exact u

theorem wh_affine {x n : ℕ} {f : ℕ → ℝ} {c e : ℝ} (le : x ≤ n)
    (bound : ∀ t, x ≤ t → ∑ i ∈ Ioc x t, f i ≤ ((t:ℝ)-x)*c + e) :
    wh f x n ≤ c * harmonic x n + e / (x+1:ℝ) := by
  have est : ∀ t, x ≤ t → ∑ i ∈ Ioc x t, (f i - c) ≤ e := by
    intro t ht
    rw [sum_sub_distrib,sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub ht]
    linarith only [bound t ht]
  have g := wh_bound le (f := fun i => f i - c) est
  rw [wh_sub,wh_const] at g
  unfold harmonic
  linarith only [g]

end

end Greedy.Harmonic.EndPoint

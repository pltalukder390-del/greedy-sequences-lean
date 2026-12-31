module

public import FollowUp.RateLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inverting the explicit modulus with natural logarithms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

open Real

theorem log_cutoff (n : ℕ) :
    log (cutoff n) = 100 * (n:ℝ)^3 * 2^n * log 2 := by
  rw [cutoff, Nat.cast_pow, log_pow]
  push_cast
  rfl

theorem half_log_two : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h ⊢
  linarith only [h]

theorem log_lower {n N : ℕ} (hn : 2 ≤ n) (bn : cutoff n ≤ N) :
    2^(n+1) ≤ log N := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b := pow_le_pow_left₀ (by norm_num) a 3
  have h : 2 ≤ 100*(n:ℝ)^3*log 2 := by
    have t := mul_le_mul b half_log_two (by norm_num) (by positivity)
    linarith only [t]
  calc
    _ = 2*2^n := by rw [pow_succ,mul_comm]
    _ ≤ 100*(n:ℝ)^3*log 2 * 2^n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = log (cutoff n) := by rw [log_cutoff]; ring
    _ ≤ _ := log_le_log (by exact_mod_cast cutoff_pos n) (by exact_mod_cast bn)

theorem loglog_lower {n N : ℕ} (hn : 2 ≤ n) (bn : cutoff n ≤ N) :
    ((n:ℝ)+1)*log 2 ≤ log (log N) := by
  have h := log_le_log (by positivity) (log_lower hn bn)
  rw [log_pow, Nat.cast_add, Nat.cast_one] at h
  exact h

theorem log_upper {n N : ℕ} (hn : 2 ≤ n) (bn : cutoff n ≤ N) (bt : N < cutoff (n+1)) :
    log N ≤ 800 * log (log N)^3 * 2^n := by
  have pn := (cutoff_pos n).trans_le bn
  have low := loglog_lower hn bn
  have p : 0 < log 2 := log_pos (by norm_num)
  have d : 0 < log (log N) := lt_of_lt_of_le (by positivity) low
  have i : (n:ℝ)+1 ≤ 2*log (log N) := by
    have v := mul_le_mul_of_nonneg_left half_log_two (show (0:ℝ) ≤ n+1 by positivity)
    linarith only [low,v]
  have sq := pow_le_pow_left₀ (by positivity) i 2
  have prod := mul_le_mul sq low (by positivity) (by positivity)
  calc
    _ ≤ log (cutoff (n+1)) := log_le_log (by exact_mod_cast pn) (by exact_mod_cast bt.le)
    _ = 200*2^n * ((((n:ℝ)+1)^2)*((n+1)*log 2)) := by
      rw [log_cutoff,Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) n]
      ring
    _ ≤ 200*2^n * ((2*log (log N))^2 * log (log N)) :=
      mul_le_mul_of_nonneg_left prod (by positivity)
    _ = _ := by ring

end Greedy.Rates

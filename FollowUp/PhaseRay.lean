module

public import FollowUp.PhaseReturns

/-!
# A monotone normalized discrepancy with a uniform tail estimate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem along (n m : ℕ) :
    3^m*disc L a n≤2^m*disc L a ((10*L)^m*n) ∧
    2^m*(disc L a ((10*L)^m*n)+4*(100*(L:ℤ)-15))≤
      3^m*(disc L a n+4*(100*(L:ℤ)-15)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨u,v⟩ := sharp_bound r ((10*L)^m*n)
    have t := mul_nonneg (show 0≤(2:ℤ)^m by positivity) u
    have w := mul_le_mul_of_nonneg_left v (show 0≤(2:ℤ)^m by positivity)
    rw [pow_succ,pow_succ,pow_succ' (10*L),mul_assoc (10*L)]
    constructor <;> linarith only [t,w,ih.1,ih.2]

theorem ray_bounds (n k m : ℕ) :
    0≤2^(k+m)*disc L a ((10*L)^(k+m)*n)-3^m*2^k*disc L a ((10*L)^k*n) ∧
    2^(k+m)*disc L a ((10*L)^(k+m)*n)-3^m*2^k*disc L a ((10*L)^k*n)≤
      4*(100*(L:ℤ)-15)*2^k*(3^m-2^m) := by
  obtain ⟨u,v⟩ := along r ((10*L)^k*n) m
  have w := mul_le_mul_of_nonneg_left u (show 0≤(2:ℤ)^k by positivity)
  have z := mul_le_mul_of_nonneg_left v (show 0≤(2:ℤ)^k by positivity)
  rw [pow_add,show (10*L)^(k+m)*n=(10*L)^m*((10*L)^k*n) by rw [Nat.add_comm k m,pow_add,mul_assoc]]
  constructor <;> linarith only [w,z]

end Greedy.Switch.Phase

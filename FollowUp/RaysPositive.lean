module

public import FollowUp.RaysSlope

/-!
# Positivity of the full scaling limit and its values at integers
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {x y : ℝ}

theorem index_nat (L n k : ℕ) : index L k (n:ℝ)=(10*L)^k*n := by
  unfold index
  rw [← Nat.cast_pow,← Nat.cast_mul,Nat.floor_natCast]

variable (r : Run (P L h) Q a)
include r

theorem integer_limit (n : ℕ) :
    (disc L a n:ℝ)≤profile L a n ∧ profile L a n≤disc L a n+(rate L:ℝ) := by
  have f := converges r (show (0:ℝ)≤n by positivity)
  have g (k : ℕ) : (disc L a n:ℝ)≤sample L a n k ∧
      sample L a n k≤disc L a n+(rate L:ℝ) := by
    have v := along r n k
    have t : (3:ℝ)^k*(disc L a n:ℝ)≤2^k*(disc L a ((10*L)^k*n):ℝ) := by
      exact_mod_cast v.1
    have u : (2:ℝ)^k*((disc L a ((10*L)^k*n):ℝ)+rate L)≤
        3^k*((disc L a n:ℝ)+rate L) := by
      exact_mod_cast v.2
    have rp : (0:ℝ)≤rate L := by exact_mod_cast (precise_law r).pos.le
    have z := mul_nonneg (pow_nonneg (show (0:ℝ)≤2 by norm_num) k) rp
    rw [sample,index_nat,div_pow,div_mul_eq_mul_div]
    constructor
    · exact (le_div_iff₀ (by positivity)).mpr (by linarith only [t])
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [u,z])
  exact ⟨ge_of_tendsto f (Eventually.of_forall fun k => (g k).1),
    le_of_tendsto f (Eventually.of_forall fun k => (g k).2)⟩

theorem limit_large (p : 8≤x) : 70*(L:ℝ)-30≤profile L a x := by
  apply ge_of_tendsto (converges r (show 0≤x by linarith))
  apply Eventually.of_forall
  intro k
  have le : 8*(10*L)^k≤ index L k x+5 := by
    apply le_trans _ (Nat.le_add_right (index L k x) 5)
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num; exact p) (by positivity)
  have e : (3:ℝ)^k*(70*(L:ℝ)-30)≤2^k*(disc L a (index L k x):ℝ) := by
    exact_mod_cast floor_count r k le
  rw [sample,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [e]

theorem limit_positive (p : 0<x) : 0<profile L a x := by
  have b : 1<((10*L:ℕ):ℝ) := by exact_mod_cast (show 1<10*L by omega)
  obtain ⟨k,u⟩ := pow_unbounded_of_one_lt (8/x) b
  have g := limit_large r ((div_lt_iff₀ p).mp u).le
  have v : (5:ℝ)≤L := by exact_mod_cast h
  rw [← limit_scale r p.le k]
  exact mul_pos (by positivity) (by linarith only [v,g])

theorem at_zero : profile L a 0=0 := by
  have e := converges r (show (0:ℝ)≤0 by norm_num)
  apply tendsto_nhds_unique e
  have f : sample L a 0=fun _ => 0 := by
    funext k
    simp [sample,index,start_zero]
  rw [f]
  exact tendsto_const_nhds

end Greedy.Switch.Rays

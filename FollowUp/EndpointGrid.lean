module

public import FollowUp.EndpointLog

/-!
# Fixed integer rectangles for rigorous logarithm bounds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

def unit : ℕ := 10000000000
def mesh : ℕ := 2048
def up (j : ℕ) : ℕ := (unit+j-1)/j
def down (j : ℕ) : ℕ := unit/j

def tile (n : ℕ) : ℕ := ∑ i ∈ Ioc (mesh*n) (mesh*(n+1)), down i

def tiles : Array ℕ := ((List.range 144).map tile).toArray

def lower (x n : ℕ) : ℕ := ∑ i ∈ Ico x n, tiles[i]?.getD 0
def upper (n : ℕ) : ℕ := ∑ i ∈ Ico mesh (mesh*n), up i

theorem up_ge {j : ℕ} (pj : 0 < j) : (unit:ℝ) * (j:ℝ)⁻¹ ≤ up j := by
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have g := Nat.mod_lt (unit+j-1) pj
  have h := Nat.mod_add_div (unit+j-1) j
  rw [Nat.mul_comm j] at h
  exact_mod_cast (show unit ≤ up j*j by unfold up; omega)

theorem down_le {j : ℕ} (pj : 0 < j) : (down j:ℝ) ≤ (unit:ℝ) * (j:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self unit j

theorem tile_bound {n : ℕ} (pn : 0 < n) :
    (tile n:ℝ) ≤ unit*(Real.log ↑(n+1:ℕ) - Real.log n) := by
  have pm : 0 < mesh := by decide
  have h := wh_log (Nat.mul_pos pm pn) (Nat.mul_le_mul_left mesh (Nat.le_succ n))
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),add_sub_add_left_eq_sub] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg unit))
  rw [tile,Nat.cast_sum,harmonic,wh,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [one_div]
  exact down_le (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1)

theorem tiles_read {i : ℕ} (hi : i < 144) : tiles[i]?.getD 0 = tile i := by
  simp [tiles,hi]

theorem lower_log {x n : ℕ} (px : 0 < x) (le : x ≤ n) (hi : n ≤ 144) :
    (lower x n:ℝ) ≤ unit*Real.log ((n:ℝ)/x) := by
  have pn := px.trans_le le
  rw [lower,Nat.cast_sum,Real.log_div (by positivity) (by positivity),
    ← sum_Ico_sub (fun i : ℕ => Real.log i) le,mul_sum]
  apply sum_le_sum
  intro i h
  rw [tiles_read ((mem_Ico.mp h).2.trans_le hi)]
  exact tile_bound (px.trans_le (mem_Ico.mp h).1)

theorem upper_logarithm {n : ℕ} (pn : 1 ≤ n) :
    (unit:ℝ)*Real.log n ≤ upper n := by
  have pm : 0 < mesh := by decide
  have h := log_wh pm (Nat.le_mul_of_pos_right mesh pn)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_sub_cancel_left] at h
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg unit)).trans
  rw [upper,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [one_div]
  exact up_ge (pm.trans_le (mem_Ico.mp hi).1)

end Greedy.Harmonic.EndPoint

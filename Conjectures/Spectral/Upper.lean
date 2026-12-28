module

public import Conjectures.Spectral.Drift

/-!
# The discrepancy has logarithmic maximal order

This is the upper bound matching the explicit pairs of excursions.
The estimate is given in terms of the number of base-b digits.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spectral

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

theorem nearby (h : (pair t ht).Run a) {i j : ℕ} (le : a i ≤ a j) :
    |err (radix t) a j-err (radix t) a i| ≤
      (radix t:ℤ)*(a j-a i) := by
  have hij := h.inc.le_iff_le.mp le
  have hspan := Form.rise (p := fun k => -a k) (x := i) (B := -1) (j-i)
    (fun m _ _ => by have := h.inc (show m < m+1 by omega); omega)
  rw [Nat.add_sub_of_le hij,Nat.cast_sub hij] at hspan
  have hb : 1 ≤ (radix t:ℤ) := by have := base_lb ht; omega
  have hm := mul_le_mul_of_nonneg_left
    (show (j:ℤ)-i ≤ a j-a i by omega) (Int.natCast_nonneg (radix t))
  have hm' := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr le)
  have hl := mul_nonneg (Int.natCast_nonneg (radix t))
      (show (0:ℤ) ≤ (j:ℤ)-i by omega)
  unfold err
  apply abs_le.mpr
  constructor <;> linarith

theorem logarithmic (h : (pair t ht).Run a) (l i : ℕ)
    (hi : a i < (radix t:ℤ)^l) :
    |err (radix t) a i| ≤ l*(2*(radix t:ℤ)^2+radix t+1) := by
  let b := (radix t:ℤ)
  have hb : 0 < b := by have := base_lb ht; unfold b; omega
  induction l generalizing i with
  | zero =>
    rw [pow_zero] at hi
    have := h.pos i
    omega
  | succ l ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    have nn : 0 ≤ (l:ℤ)*(2*b^2+b+1) := by positivity
    by_cases early : a i < b
    · have H := nearby h (h.inc.monotone (Nat.zero_le i))
      have eq : err (radix t) a 0 = 1 := by simp [err,first h]
      rw [eq,first h] at H
      have hm := mul_le_mul_of_nonneg_left (show a i-1 ≤ b by omega) hb.le
      unfold b at *
      rw [abs_le] at H ⊢
      constructor <;> linarith [sq_nonneg (radix t:ℤ)]
    obtain ⟨j,hlo,hhi⟩ := bracket h (x := a i/b) (by
      rw [first h,Int.le_ediv_iff_mul_le hb,one_mul]
      exact le_of_not_gt early)
    have low : b*a j ≤ a i := by
      simpa [mul_comm] using (Int.le_ediv_iff_mul_le hb).mp hlo
    have high : a i < b*a (j+1) := by
      simpa [mul_comm] using (Int.ediv_lt_iff_lt_mul hb).mp hhi
    rw [pow_succ',show (radix t:ℤ) = b from rfl] at hi
    have est := ih j (lt_of_mul_lt_mul_left (low.trans_lt hi) hb.le)
    obtain ⟨u,hu,eu⟩ := lift_term h j
    have hq := nearby h (i := u) (j := i) (by rw [hu]; exact low)
    have hm := mul_le_mul_of_nonneg_left (gap h j) hb.le
    rw [hu,eu] at hq
    have hd : a i-b*a j ≤ 2*b := by linarith
    have hm' := mul_le_mul_of_nonneg_left hd hb.le
    unfold b at *
    rw [abs_le] at est hq ⊢
    constructor <;> linarith

end Greedy.Spectral

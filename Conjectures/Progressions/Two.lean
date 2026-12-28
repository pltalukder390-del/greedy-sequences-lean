module

public import Conjectures.Progressions.Block

/-!
# The exact upper bound for two summands

The threshold function grows by at most three per step.  Every three
positions past d thus add at least one hole.  In the first block only
one of the two columns contributes, and its growth can be bounded by
2/3 with rounding.  A violation of the claimed pointwise upper bound
would beat the extremal initial block, strictly at offset zero.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP.Shape

variable {P : Shape} {a : ℕ → ℤ}

theorem two_value (hs : P.s = 2) (a : ℕ → ℤ) (i : ℕ) :
    P.form.value a i = a i + a (i+P.d) := by
  simp [value,hs,sum_range_succ]

theorem two_rank (hs : P.s = 2) (h : P.form.Run a) (i : ℕ) :
    P.rank a i = (i : ℤ) + 1 + P.d + eta a i + eta a (i+P.d) := by
  rw [rank,two_value hs,eta_eq h,eta_eq h]
  omega

private theorem eta_le_sub (hs : P.s = 2) (h : P.form.Run a) (j : ℕ) :
    eta a j ≤ j-P.d := by
  have hw : P.width = P.d := by simp [width,hs]
  by_cases he : eta a j = 0
  · omega
  have hl := (inverse h j (eta a j-1)).mp (by omega)
  have := rank_lb h (eta a j-1)
  omega

theorem two_initial_rank (hs : P.s = 2) (h : P.form.Run a) :
    P.rank a 0 = (P.d : ℤ)+1 := by
  have := eta_le_sub hs h 0
  have := eta_le_sub hs h P.d
  rw [two_rank hs h, Nat.zero_add]
  omega

/-- At the start, beta(j) = eta(d+j) lies between j/2 and (2j+1)/3. -/
theorem initial_column (hs : P.s = 2) (h : P.form.Run a) {j : ℕ} (hj : j < P.d) :
    j ≤ 2*eta a (j+P.d) ∧ 3*eta a (j+P.d) ≤ 2*j+1 := by
  have lo (i : ℕ) (hi : i < P.d) : i ≤ 2*eta a (i+P.d) := by
    let m := eta a (i+P.d)
    have hm : m ≤ i := by have := eta_le_sub hs h (i+P.d); unfold m; omega
    have hr : (↑(i+P.d) : ℤ) < P.rank a m := by
      have := inverse h (i+P.d) m
      unfold m at *
      omega
    rw [two_rank hs h] at hr
    have := eta_le_sub hs h m
    have := eta_le_sub hs h (m+P.d)
    change i ≤ 2*m
    omega
  refine ⟨lo j hj, ?_⟩
  let m := eta a (j+P.d)
  change 3*m ≤ 2*j+1
  by_cases hm : m = 0
  · omega
  have hr := (inverse h (j+P.d) (m-1)).mp (by unfold m at *; omega)
  rw [two_rank hs h] at hr
  have hm' : m ≤ j := by have := eta_le_sub hs h (j+P.d); unfold m; omega
  have := lo (m-1) (by omega)
  omega

theorem two_rank_rise (hs : P.s = 2) (h : P.form.Run a) (i j : ℕ) :
    P.rank a (i+j) ≤ P.rank a i + 3*(j : ℤ) := by
  have h1 := Form.rise (p := a) (x := i) (B := 2) j (fun n _ _ => gap_two h n)
  have h2 := Form.rise (p := a) (x := i+P.d) (B := 2) j (fun n _ _ => gap_two h n)
  rw [rank,rank,two_value hs,two_value hs,show i+j+P.d = i+P.d+j by omega]
  omega

/-- Each full group of three positions contributes at least one more hole. -/
theorem third (hs : P.s = 2) (h : P.form.Run a) {k : ℕ} (hk : P.d ≤ k) (j : ℕ) :
    eta a k + j/3 ≤ eta a (k+j) := by
  let m := eta a k
  have hr : P.rank a m ≤ (k : ℤ)+3 := by
    by_cases hm : m = 0
    · rw [hm,two_initial_rank hs h]
      omega
    have hu := (inverse h k (m-1)).mp (by unfold m at *; omega)
    have h1 := two_rank_rise hs h (m-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1
    omega
  by_cases hj : j/3 = 0
  · have := eta_mono h (show k ≤ k+j by omega)
    omega
  have ht : P.rank a (m+(j/3-1)) ≤ (↑(k+j) : ℤ) := by
    have := two_rank_rise hs h m (j/3-1)
    omega
  have := (inverse h _ _).mpr ht
  change m+j/3 ≤ _
  omega

theorem two_upper (hs : P.s = 2) (h : P.form.Run a) (k : ℕ) :
    P.deviation a k ≤ (P.d : ℤ)-1 := by
  have he : P.deviation a k = P.rank a k - 2*((k : ℤ)+1) := by
    unfold deviation rank
    rw [hs,Nat.cast_ofNat]; ring
  rw [he]
  by_cases hk : k < P.d
  · have := eta_le_sub hs h k
    have := eta_le_sub hs h (k+P.d)
    rw [two_rank hs h]
    omega
  by_contra! bad
  have lt : (∑ j ∈ range P.d, (P.rank a j + 2*(k : ℤ))) <
      ∑ j ∈ range P.d, P.rank a (k+j) := by
    apply sum_lt_sum
    · intro j hj
      have hj' := mem_range.mp hj
      have := (initial_column hs h hj').2
      have := eta_le_sub hs h j
      have := third hs h (show P.d ≤ k by omega) j
      have := third hs h (show P.d ≤ k+P.d by omega) j
      rw [two_rank hs h] at bad
      rw [two_rank hs h,two_rank hs h,show k+j+P.d = k+P.d+j by omega]
      omega
    · refine ⟨0,mem_range.mpr P.hd,?_⟩
      rw [two_initial_rank hs h,Nat.add_zero]
      omega
  rw [sum_add_distrib,sum_const,card_range,Int.nsmul_eq_mul] at lt
  have hu := (block_extrema h k).2
  rw [block,block,total_add,total_add] at hu
  simp only [Nat.zero_add,Nat.cast_zero,mul_zero,sub_zero,w,hs,
    Nat.cast_mul,Nat.cast_ofNat] at hu
  linarith

/-- The upper bound implies sigma ≤ d, hence the complementary lower bound. -/
theorem two_deviation (hs : P.s = 2) (h : P.form.Run a) (k : ℕ) :
    (P.d : ℤ)-2 ≤ 2*P.deviation a k ∧ P.deviation a k ≤ (P.d : ℤ)-1 := by
  refine ⟨?_, two_upper hs h k⟩
  have aux (n : ℕ) : (n : ℤ) - 2*eta a n ≤ P.d := by
    have hu : (n : ℤ) < P.rank a (eta a n) := by
      have := inverse h n (eta a n)
      omega
    have hb := two_upper hs h (eta a n)
    unfold rank at hu
    unfold deviation at hb
    rw [hs,Nat.cast_ofNat] at hb
    omega
  have := aux k
  have := aux (k+P.d)
  rw [deviation,two_value hs,hs,Nat.cast_ofNat]
  have := eta_eq h k
  have := eta_eq h (k+P.d)
  omega

end Greedy.AP.Shape

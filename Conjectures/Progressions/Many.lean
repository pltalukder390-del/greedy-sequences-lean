module

public import Conjectures.Progressions.Block
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sharp upper bounds for three or more equally spaced summands

The first w = sd indices have eta = 0.  In the exceptional right-end
case, this erases all but at most k summands from the area at k.  The two
Young comparisons now trap X between dw and A, in this order.  This
bound is independent of any residue condition on the positions.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP.Shape

variable {P : Shape} {a : ℕ → ℤ}

theorem twice_moment (P : Shape) :
    2*P.moment = (P.w : ℤ)*((P.s : ℤ)-1) := by
  have he := congrArg (Nat.cast (R := ℤ)) (sum_range_id_mul_two P.s)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
    Nat.cast_sub (show 1 ≤ P.s by have := P.hs; omega), Nat.cast_one] at he
  rw [moment, ← sum_mul, w, Nat.cast_mul]
  linarith [congrArg (· * (P.d : ℤ)) he]

theorem moment_ge (hs : 3 ≤ P.s) : (P.w : ℤ) ≤ P.moment := by
  have he := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ (P.s : ℤ)-1 by omega)
    (Int.natCast_nonneg P.w)
  linarith [P.twice_moment]

theorem eta_before (h : P.form.Run a) {n : ℕ}
    (hn : (n : ℤ) < P.moment + P.s - 1) : eta a n = 0 := by
  have hr : P.moment + P.s - 1 ≤ P.rank a 0 := by
    rw [rank_formula h,base,Nat.cast_zero, zero_add,mul_one]
    have ht : 0 ≤ ∑ j ∈ range P.s, (eta a (0+j*P.d) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    omega
  have := inverse h n 0
  omega

theorem many_block (hs : 3 ≤ P.s) (h : P.form.Run a) (k : ℕ) :
    (P.d : ℤ)*P.w ≤ P.block a k ∧ P.block a k ≤ P.mass := by
  have hz : area a P.w = 0 := by
    unfold area total
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    have := moment_ge hs
    rw [eta_before h (by omega), Nat.cast_zero]
  have he : P.block a 0 = P.mass := by
    rw [block_formula h, Nat.zero_add, hz]
    simp [area, total]
  have hb := block_extrema h k
  rw [he, bound] at hb
  omega

theorem rank_move (h : P.form.Run a) {i j : ℕ} (hij : i ≤ j) :
    P.rank a i + ((P.s : ℤ)-1)*((j : ℤ)-i) ≤ P.rank a j := by
  have he : (∑ l ∈ range P.s, (eta a (i+l*P.d) : ℤ)) ≤
      ∑ l ∈ range P.s, (eta a (j+l*P.d) : ℤ) :=
    sum_le_sum fun l _ => Int.ofNat_le.mpr (eta_mono h (by omega))
  rw [rank_formula h,rank_formula h,base,base]
  linarith

theorem lambda_eq (h : P.form.Run a) (k : ℕ) :
    P.deviation a k = P.moment - ((k : ℤ)+1) +
      ∑ j ∈ range P.s, (eta a (k+j*P.d) : ℤ) := by
  have hr := rank_formula h k
  unfold rank base at hr
  unfold deviation
  linarith

private theorem many_upper (hs : 3 ≤ P.s) (h : P.form.Run a) (k : ℕ) :
    P.deviation a k ≤ P.moment-1 := by
  have hu := (many_block hs h k).2
  rw [block_formula h,area,w,← rectangle (fun i => (eta a i : ℤ))] at hu
  have hle : (∑ _i ∈ range P.d, ∑ j ∈ range P.s, (eta a (k+j*P.d) : ℤ)) ≤
      ∑ i ∈ range P.d, ∑ j ∈ range P.s, (eta a (k+i+j*P.d) : ℤ) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => Int.ofNat_le.mpr (eta_mono h (by omega))
  rw [sum_const, card_range, Int.nsmul_eq_mul] at hle
  have hd : 0 < (P.d : ℤ) := by exact_mod_cast P.hd
  rw [lambda_eq h]
  apply le_of_mul_le_mul_left _ hd
  linarith

private theorem many_lower (hs : 3 ≤ P.s) (h : P.form.Run a) (k : ℕ) :
    ((P.s : ℤ)-1)*((P.d : ℤ)-1) ≤ 2*P.deviation a k := by
  have hd : 0 < (P.d : ℤ) := by exact_mod_cast P.hd
  by_cases hk : k+1 < P.d
  · have hp := moment_ge hs
    have hw : (P.w : ℤ) = (P.s : ℤ)*P.d := Nat.cast_mul _ _
    have hs' := Nat.le_mul_of_pos_left P.d (show 0 < P.s by omega)
    have hz : 0 ≤ ∑ j ∈ range P.s, (eta a (k+j*P.d) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    rw [lambda_eq h]
    rw [hw] at hp
    have : (P.d : ℤ) ≤ (P.s : ℤ)*P.d := by exact_mod_cast hs'
    linarith
  let b := k+1-P.d
  have hb : (b : ℤ) = (k : ℤ)+1-P.d := by unfold b; omega
  have hsum : (∑ j ∈ range P.d, (P.rank a (b+j) +
      ((P.s : ℤ)-1)*(((P.d : ℤ)-1)-j))) ≤ ∑ _j ∈ range P.d, P.rank a k := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have he : ((P.d : ℤ)-1)-j = (k : ℤ)-↑(b+j) := by omega
    rw [he]
    exact rank_move h (by omega)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range,
    Int.nsmul_eq_mul] at hsum
  have ht := congrArg (Nat.cast (R := ℤ)) (sum_range_id_mul_two P.d)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
    Nat.cast_sub (show 1 ≤ P.d from P.hd), Nat.cast_one] at ht
  have hl := (many_block hs h b).1
  rw [block,total_add,w,Nat.cast_mul,hb] at hl
  have he : P.deviation a k = P.rank a k - (P.s : ℤ)*((k : ℤ)+1) := by
    rw [deviation,rank]; ring
  rw [he]
  apply le_of_mul_le_mul_left _ hd
  linarith [congrArg (fun t => ((P.s : ℤ)-1)*t) ht]

theorem many_deviation (hs : 3 ≤ P.s) (h : P.form.Run a) (k : ℕ) :
    ((P.s : ℤ)-1)*((P.d : ℤ)-1) ≤ 2*P.deviation a k ∧
    P.deviation a k ≤ P.moment-1 :=
  ⟨many_lower hs h k, many_upper hs h k⟩

end Greedy.AP.Shape

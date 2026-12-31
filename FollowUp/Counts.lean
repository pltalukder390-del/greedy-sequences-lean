module

public import FollowUp.Blocks

/-!
# Exact counts on multiples of ten and bounds inside a block
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal.Count
open Several

variable {a : ℕ → ℤ}

def W (n : ℕ) := (n-4)/10

theorem shift_Z (h : Process 3 a) (n : ℕ) :
    Z a (W (n+1)) = Z a (W n) + if n%30 = 3 then bit a (n+1) else 0 := by
  by_cases e : W (n+1) = W n
  · rw [e]
    by_cases r : n%30 = 3
    · have hn : n = 3 := by unfold W at e; omega
      subst n
      rw [ite_eq_left (by decide : 3%30 = 3)]
      have f := bit4 h 0
      rw [ite_eq_left rfl] at f
      rw [show bit a (3+1) = 0 from f,add_zero]
    rw [ite_eq_right r,add_zero]
  have s : W (n+1) = W n+1 := by unfold W at *; omega
  have eq : n+1 = 10*(W n+1)+4 := by unfold W at *; omega
  rw [s,Z_succ,zeroBit]
  by_cases r : n%30 = 3
  · rw [ite_eq_left r,ite_eq_left (by omega : (W n+1)%3 = 0)]
    have f := bit4 h (W n+1)
    rw [← eq,ite_eq_right (by omega : W n+1 ≠ 0)] at f
    rw [f]
  rw [ite_eq_right r,ite_eq_right (by omega : (W n+1)%3 ≠ 0)]

theorem exact_Z (h : Process 3 a) (n : ℕ) : Z a (10*n) = ↑(n/3) - Z a n := by
  induction n with
  | zero =>
    have hz : Z a 0 = 0 := rfl
    norm_num [hz]
  | succ n ih =>
    rw [Z_block h,ih,Z_succ,zeroBit]
    split <;> omega

theorem exact_H (h : Process 3 a) (n : ℕ) :
    H a (10*n) = ↑(n-1) - H a n + Z a (W n) := by
  induction n with
  | zero =>
    have hz : Z a (W 0) = 0 := rfl
    have hh : H a 0 = 0 := rfl
    norm_num [hh,hz]
  | succ n ih =>
    rw [H_block h,ih,H_succ,shift_Z h]
    by_cases z : n = 0
    · have yes : Occurs a ↑(n+1) := ⟨0,by rw [h.first]; omega⟩
      have b : bit a (n+1) = 0 := by unfold bit; rw [ite_eq_left yes]
      rw [b,ite_eq_left z]
      omega
    rw [ite_eq_right z]
    omega

theorem total_mono {f : ℕ → ℤ} (hf : ∀ i, 0 ≤ f i) : Monotone (total f) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [total]
  exact le_add_of_nonneg_right (hf _)

theorem H_mono (a : ℕ → ℤ) : Monotone (H a) :=
  total_mono fun i => (pos_bit a i).1.trans (pos_bit a i).2.1

theorem Z_mono (a : ℕ → ℤ) : Monotone (Z a) :=
  total_mono fun i => (pos_bit a i).1

theorem inside_block (h : Process 3 a) (x : ℕ) :
    (H a (10*(x/10)) ≤ H a x ∧ H a x ≤ H a (10*(x/10))+2) ∧
    (Z a (10*(x/10)) ≤ Z a x ∧ Z a x ≤ Z a (10*(x/10))+2) := by
  let n := x/10
  have low : 10*n ≤ x := by unfold n; omega
  have hi : x ≤ 10*(n+1) := by unfold n; omega
  refine ⟨⟨H_mono a low,(H_mono a hi).trans ?_⟩,⟨Z_mono a low,(Z_mono a hi).trans ?_⟩⟩
  · change H a (10*(n+1)) ≤ H a (10*n)+2
    unfold H
    rw [decade_sum _ n (fun r l u f s => (vanishes h n r l u f s).1)]
    have := (pos_bit a (10*n+4)).2.2
    have := (pos_bit a (10*n+7)).2.2
    omega
  change Z a (10*(n+1)) ≤ Z a (10*n)+2
  rw [Z_block h]
  have := (pos_bit a (n+1)).1.trans (pos_bit a (n+1)).2.1
  split <;> omega

theorem first_three (h : Process 3 a) (n : ℕ) :
    H a (10*n+3) = H a (10*n) ∧ Z a (10*n+3) = Z a (10*n) := by
  have v (r : ℕ) (lo : 0 < r) (hi : r ≤ 3) :=
    vanishes h n r lo (by omega) (by omega) (by omega)
  obtain ⟨a1,b1⟩ := v 1 (by decide) (by decide)
  obtain ⟨a2,b2⟩ := v 2 (by decide) (by decide)
  obtain ⟨a3,b3⟩ := v 3 (by decide) (by decide)
  change H a (10*n)+bit a (10*n+1)+bit a (10*n+2)+bit a (10*n+3) = H a (10*n) ∧
    Z a (10*n)+zeroBit a (10*n+1)+zeroBit a (10*n+2)+zeroBit a (10*n+3) = Z a (10*n)
  omega

end Greedy.Decimal.Count

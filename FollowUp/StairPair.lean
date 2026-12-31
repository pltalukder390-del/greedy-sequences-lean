module

public import FollowUp.StairArithmetic

/-!
# Consecutive lag sums and the first hole
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

abbrev pair (d : ℕ) := descending 2 d

theorem pair_shape (d : ℕ) : Shape 2 d (pair d) := by
  simpa [pair] using descending_shape (by decide : 2 ≤ 2) d

theorem pair_zero (d : ℕ) : pair d 0 = d := by simp [pair,descending]

theorem pair_one (d : ℕ) : pair d 1 = 0 := by simp [pair,descending]

theorem pair_weight (d : ℕ) : weight 2 (pair d) = d := by
  simp [weight,sum_range_succ,pair_zero,pair_one]

theorem pair_critical (d : ℕ) : critical 2 d = 2*d+2 := by simp [critical]

theorem even_hole (d : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    holes 2 (pair d) a (2*k) = a k + a (k+d) := by
  rw [(pair_shape d).at_head]
  simp [row,sum_range_succ,pair_zero,pair_one,add_comm]

theorem odd_hole (d : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    holes 2 (pair d) a (2*k+1) = a k + a (k+d+1) := by
  rw [(pair_shape d).at_row a k (by decide : 1 ≤ 2)]
  simp [row,sum_range_succ,pair_zero,pair_one,add_comm]

variable {d h i j k r : ℕ} {a : ℕ → ℕ}

theorem Run.pair_first (u : Run 2 d h (pair d) a) (o : a 0 = h) (p : 0 < h) :
    holes 2 (pair d) a 0 = 2*h+d := by
  have e := even_hole d a 0
  simp only [Nat.mul_zero,Nat.zero_add,o] at e
  have b := first_sum u.inc d
  have t := u.initial o d (by omega)
  have := t d le_rfl
  rw [Nat.zero_add] at this
  omega

theorem Run.source_below {s : ℕ} {b : ℕ → ℕ} (u : Run s d h b a)
    (p : 0 < a 0) (j : ℕ) : a (j/s+b (j%s)) < holes s b a j := by
  have pos (i : ℕ) := p.trans_le (u.inc.monotone (Nat.zero_le i))
  have t := u.toShape.above pos (j/s) (j%s) (Nat.mod_lt j u.toShape.pos)
  simpa [shift,holes] using t

theorem Block.inside {z : ℕ → ℕ} (v : Block z k r) (l : k ≤ j) (u : j < k+r) :
    gap z j = 1 := by
  have e := v.step (show j-k < r by omega)
  rwa [Nat.add_sub_of_le l] at e

theorem Run.pair_even (u : Run 2 d h (pair d) a) (k : ℕ) :
    gap (holes 2 (pair d) a) (2*k) = gap a (k+d) := by
  simpa only [Nat.add_zero,pair_zero] using u.copy k (by decide : 0 < 2)

theorem Run.pair_odd (u : Run 2 d h (pair d) a) (k : ℕ) :
    gap (holes 2 (pair d) a) (2*k+1) = gap a k := by
  simpa only [Nat.add_zero,pair_one] using u.copy k (by decide : 1 < 2)

end Greedy.Stair

module

public import Conjectures.Progressions.Inverse

/-!
# A block of d biases

Summing over d consecutive starts turns the s columns into one interval
of length w = s*d. Discrete Young duality then compares the centered
block sum X(k) with the negative of X at a strictly smaller argument.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP

theorem rectangle (u : ℕ → ℤ) (k d s : ℕ) :
    (∑ i ∈ range d, ∑ j ∈ range s, u (k+i+j*d)) = total u (k+s*d)-total u k := by
  rw [sum_comm]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, ← Nat.add_assoc]
    have tail : (∑ i ∈ range d, u (k+i+s*d)) = total u (k+s*d+d)-total u (k+s*d) := by
      rw [total_add]
      exact sum_congr rfl (fun i _ => by rw [show k+i+s*d = k+s*d+i by omega])
    rw [tail]
    omega

namespace Shape

def moment (P : Shape) := ∑ j ∈ range P.s, (j : ℤ)*P.d

def base (P : Shape) (i : ℕ) := ((P.s : ℤ)-1)*((i : ℤ)+1) + P.moment

def mass (P : Shape) := total P.base P.d

def w (P : Shape) := P.s*P.d

def bound (P : Shape) := P.mass + (P.d : ℤ)*P.w

def block (P : Shape) (a : ℕ → ℤ) (k : ℕ) :=
  total (P.rank a) (k+P.d) - total (P.rank a) k - (P.w : ℤ)*k

variable {P : Shape} {a : ℕ → ℤ}

theorem w_pos (P : Shape) : 0 < P.w :=
  Nat.mul_pos (by have := P.hs; omega) P.hd

theorem mass_nonneg (P : Shape) : 0 ≤ P.mass := by
  have hs : 0 ≤ (P.s : ℤ)-1 := by have := P.hs; omega
  have hp : 0 ≤ P.moment := sum_nonneg fun _ _ => by positivity
  unfold mass total base
  apply sum_nonneg
  intro i _
  positivity

theorem bound_pos (P : Shape) : 0 < P.bound := by
  have := P.hd
  have := P.w_pos
  have := P.mass_nonneg
  unfold bound
  positivity

theorem rank_formula (h : P.form.Run a) (i : ℕ) :
    P.rank a i = P.base i + ∑ j ∈ range P.s, (eta a (i+j*P.d) : ℤ) := by
  have he (j : ℕ) : a (i+j*P.d) =
      ((i : ℤ)+1) + (j : ℤ)*P.d + (eta a (i+j*P.d) : ℤ) := by
    rw [eta_eq h, Nat.cast_add, Nat.cast_mul]
    ring
  unfold rank base moment
  rw [value]
  simp only [he, sum_add_distrib, sum_const, card_range, Int.nsmul_eq_mul]
  ring

theorem block_formula (h : P.form.Run a) (k : ℕ) :
    P.block a k = P.mass - (P.d : ℤ)*k + (area a (k+P.w)-area a k) := by
  have hb (i : ℕ) : P.base (k+i) = P.base i + ((P.s : ℤ)-1)*k := by
    rw [base, base, Nat.cast_add]
    ring
  have hs := rectangle (fun i => (eta a i : ℤ)) k P.d P.s
  rw [block, total_add]
  simp only [rank_formula h, hb, sum_add_distrib, sum_const, card_range, Int.nsmul_eq_mul]
  rw [hs]
  simp only [mass, area, w, total, Nat.cast_mul]
  ring

/-- From the left endpoint we obtain a lower bound, with the block
starting at eta k on the inverse side. -/
theorem block_left (h : P.form.Run a) (k : ℕ) :
    P.bound ≤ P.block a k + P.block a (eta a k) := by
  have hlo := young h (k+P.w) (eta a k+P.d)
  rw [Nat.cast_add, Nat.cast_add] at hlo
  rw [block_formula h k, block, bound]
  linarith [young_eq h k]

/-- From the right endpoint we obtain the opposite inequality, using the
block *ending* just before eta (k+w-1). This endpoint choice matters. -/
theorem block_right (h : P.form.Run a) {k m : ℕ}
    (hm : eta a (k+P.w-1) = m+P.d) :
    P.block a k + P.block a m ≤ P.bound := by
  have hr := young_prev h (show 0 < k+P.w by have := P.w_pos; omega)
  rw [hm, Nat.cast_add, Nat.cast_add] at hr
  rw [block_formula h k, block, bound]
  linarith [young h k m]

/-- X(0) is the largest block bias. Reflecting it through M/2 gives
a lower bound.  The exceptional case needs only the last k positions
in [0,w+k), because [0,w) contributes exactly the initial area. -/
theorem block_extrema (h : P.form.Run a) (k : ℕ) :
    P.bound - P.block a 0 ≤ P.block a k ∧ P.block a k ≤ P.block a 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    constructor
    · have hl := block_left h k
      by_cases hk : 0 < k
      · have := (ih _ (eta_lt h hk)).2
        omega
      · have he : eta a k = 0 := by
          have := inverse h k 0
          have := rank_lb h 0
          omega
        rw [he] at hl
        omega
    · let m := eta a (k+P.w-1)
      by_cases hm : P.d ≤ m
      · have ht : m < k+P.d := eta_right h k
        have hr := block_right h (k := k) (m := m-P.d) (Nat.sub_add_cancel hm).symm
        have := (ih (m-P.d) (by omega)).1
        omega
      · have hseg : area a (P.w+k) - area a P.w ≤ ((↑(P.w+k) : ℤ)-P.w)*P.d := by
          apply segment_le (by omega)
          intro i _ hi
          have he : eta a i ≤ m := eta_mono h (by omega : i ≤ k+P.w-1)
          omega
        have hn : 0 ≤ area a k := by
          unfold area total
          exact sum_nonneg fun _ _ => Int.natCast_nonneg _
        have h0 : area a 0 = 0 := by simp [area,total]
        rw [Nat.cast_add,add_sub_cancel_left, Nat.add_comm P.w] at hseg
        rw [block_formula h k,block_formula h 0,Nat.zero_add,Nat.cast_zero,h0]
        linarith

end Shape
end Greedy.AP

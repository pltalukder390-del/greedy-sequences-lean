module

public import FollowUp.ScaleReduction

/-!
# Two marked positions in every sufficiently long interval

The selected odd neighbours on both sides of 4(2u+1) give two holes
at level zero. Propagating the two holes yields complete progressions
at every level. The normalized positions differ by exactly two.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Several ShortGaps

variable {p q x k j : ℕ} {a : ℕ → ℤ}

def unitAt (k : ℕ) := 2*4^k
def scale (p k : ℕ) := unitAt k*p^(k+1)

theorem unit_pos (k : ℕ) : 0 < unitAt k := by unfold unitAt; positivity
theorem scale_pos (op : Odd p) (k : ℕ) : 0 < scale p k :=
  Nat.mul_pos (unit_pos _) (pow_pos op.pos _)

theorem scale_step (p k : ℕ) : scale p (k+1)=4*p*scale p k := by
  unfold scale unitAt
  ring

theorem scale_mono (op : Odd p) (jk : j ≤ k) : scale p j ≤ scale p k := by
  unfold scale unitAt
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jk))
    (Nat.pow_le_pow_right op.pos (by omega))

theorem Pair.other_seed (h : Pair p q a) (t : ℕ) :
    Output (rule p h.left) a ↑(2*p*(7+16*t)) := by
  have z : Occurs a ↑(4*(1+2*t)) := h.always 1 (odd_step t)
  have w := h.odd_selected (show Odd (3+8*t) by rw [Nat.odd_iff]; omega)
  have d : Duo a ↑(3+8*t) := ⟨w,by rw [show (↑(3+8*t):ℤ)+1=↑(4*(1+2*t)) by omega]; exact z⟩
  obtain ⟨i,e,f⟩ := h.run.consecutive d
  exact h.generate ⟨i,by rw [valS]; omega⟩

theorem Pair.lower (h : Pair p q a) (k t : ℕ) :
    Hole a (scale p k*(7+16*t)) := by
  induction k with
  | zero =>
    rw [scale,unitAt,pow_zero,mul_one,pow_one]
    exact (h.sources (by have := h.left.pos; positivity)).mpr (.inl (h.other_seed t))
  | succ k ih =>
    rw [scale_step,mul_assoc]
    exact h.propagate ih

theorem Pair.upper (h : Pair p q a) (k t : ℕ) :
    Hole a (scale p k*(9+16*t)) := by
  rw [show 9+16*t=1+8*(1+2*t) by omega]
  exact h.sufficient k (odd_step t)

theorem cover {A : ℕ} (pos : 0 < A) (x : ℕ) :
    ∃ t, x < A*(7+16*t) ∧ A*(9+16*t) ≤ x+18*A := by
  let t := (x+9*A)/(16*A)
  have pp : 0 < 16*A := by positivity
  have lo : 16*A*t ≤ x+9*A := Nat.mul_div_le _ _
  have hi : x+9*A < 16*A*(t+1) := by
    rw [mul_comm (16*A),← Nat.div_lt_iff_lt_mul pp]
    exact Nat.lt_succ_self _
  refine ⟨t,?_,?_⟩ <;> linarith

/-- The right translate of every hole in (x,x+n] is a hole. -/
def Preserves (a : ℕ → ℤ) (x s n : ℕ) :=
  ∀ z : ℕ, x < z → z ≤ x+n → Hole a z → Hole a (z+s)

theorem Pair.translated (h : Pair p q a) {n s : ℕ}
    (same : Preserves a x s n) (long : 18*scale p k ≤ n) :
    ∃ t, Hole a (scale p k*(7+16*t)+s) ∧ Hole a (scale p k*(9+16*t)+s) := by
  have pp := scale_pos h.left k
  obtain ⟨t,lo,hi⟩ := cover pp x
  have mid := Nat.mul_lt_mul_of_pos_left (show 7+16*t < 9+16*t by omega) pp
  exact ⟨t,same _ lo (by omega) (h.lower k t),same _ (by omega) (by omega) (h.upper k t)⟩

end Greedy.TwoScales

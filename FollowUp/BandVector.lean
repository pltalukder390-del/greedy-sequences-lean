module

public import FollowUp.BandDigits

/-!
# Parallel prefix sums and comparisons

Every field is an unsigned integer. The top bit of each field acts as
a guard for the final subtraction. The proof rules out borrowing across
fields without assuming the result of the comparison.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def spread (b : ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => w
  | f+1 =>
    let z := spread b w f
    z + (z <<< (b * bits f))

theorem spread_digit {b n w i : ℕ} {s : ℕ → ℕ} (hi : i < n)
    (size : n < bits b) (mono : Monotone s) (bound : ∀ j, s j ≤ j)
    (step : ∀ j, j < n → s (j+1) = s j + digit b w j) (f : ℕ) :
    digit b (spread b w f) i = s (i+1) - s (i+1-bits f) := by
  induction f generalizing i with
  | zero =>
    rw [spread,bits_zero,Nat.add_sub_cancel,step i hi,Nat.add_sub_cancel_left]
  | succ f ih =>
    let z := spread b w f
    have combine (j : ℕ) (hj : j < n) :
        digit b z j + digit b (z <<< (b*bits f)) j =
          s (j+1) - s (j+1-bits (f+1)) := by
      rw [bits_step,show digit b z j = _ from ih hj]
      by_cases e : j < bits f
      · rw [digit_earlier _ _ _ _ e,add_zero,
          show j+1-bits f = 0 by omega,show j+1-bits f*2 = 0 by omega]
      have le : bits f ≤ j := by omega
      rw [digit_later _ _ _ _ le,show digit b z (j-bits f) = _ from ih (by omega),
        show j-bits f+1 = j+1-bits f by omega,
        show j+1-bits f-bits f = j+1-bits f*2 by omega]
      have := mono (show j+1-bits f*2 ≤ j+1-bits f by omega)
      have := mono (show j+1-bits f ≤ j+1 by omega)
      omega
    have fit : ∀ j, j ≤ i → digit b z j + digit b (z <<< (b*bits f)) j < bits b := by
      intro j le
      rw [combine _ (by omega)]
      have := bound (j+1)
      omega
    rw [spread,digit_add fit]
    exact combine _ hi

theorem prefix_digit {b n w i f : ℕ} {s : ℕ → ℕ} (hi : i < n)
    (size : n < bits b) (hf : n ≤ bits f) (mono : Monotone s) (bound : ∀ j, s j ≤ j)
    (step : ∀ j, j < n → s (j+1) = s j + digit b w j) :
    digit b (spread b w f) i = s (i+1) := by
  rw [spread_digit hi size mono bound step,show i+1-bits f = 0 by omega]
  have := bound 0
  omega

theorem high_clear {h x : ℕ} (hx : x < bits (h+1)) (hc : x.testBit h = false) :
    x < bits h := by
  by_contra! bad
  rw [bits_step] at hx
  have e : x / bits h = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [bits_eq] at e
  rw [Nat.testBit_eq_decide_div_mod_eq,e] at hc
  contradiction

/-- The subtractands are first cut to n digits. Only these n positions matter. -/
def sweeps (h f n x y : ℕ) : Bool :=
  let u := cutBits ((h+1)*n) x
  let v := cutBits ((h+1)*n) y
  u ≤ v && ((v-u) &&& grow (h+1) (bits h) f) == 0

theorem sweeps_le {h f n x y : ℕ} (hf : n ≤ bits f)
    (hx : ∀ i < n, digit (h+1) x i < bits h)
    (e : sweeps h f n x y = true) (i : ℕ) (hi : i < n) :
    digit (h+1) x i ≤ digit (h+1) y i := by
  let u := cutBits ((h+1)*n) x
  let v := cutBits ((h+1)*n) y
  simp only [sweeps,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  have eq : u+(v-u) = v := Nat.add_sub_of_le e.1
  have clear (j : ℕ) (hj : j < n) : digit (h+1) (v-u) j < bits h := by
    apply high_clear (digit_lt _ _ _)
    rw [digit_bit,decide_eq_true (Nat.lt_succ_self h),Bool.true_and]
    have lh : bits h < bits (h+1) := by rw [bits_step]; have := bits_pos h; omega
    have rep := grow_block lh (lt_of_lt_of_le hj hf) (Nat.lt_succ_self h)
    rw [bits_eq h,Nat.testBit_two_pow,decide_eq_true rfl] at rep
    rw [← bits_eq h] at rep
    have m : ((v-u) &&& grow (h+1) (bits h) f).testBit ((h+1)*j+h) = false := by
      rw [show (v-u) &&& grow (h+1) (bits h) f = 0 from e.2,Nat.zero_testBit]
    rw [Nat.testBit_and,rep,Bool.and_true] at m
    exact m
  have fit (j : ℕ) (hj : j ≤ i) : digit (h+1) u j + digit (h+1) (v-u) j < bits (h+1) := by
    have lt : j < n := by omega
    have := clear j lt
    have := hx j lt
    rw [show digit (h+1) u j = _ from digit_trim x lt,bits_step]
    omega
  have fin := digit_add fit
  rw [eq,show digit (h+1) v i = _ from digit_trim y hi,
    show digit (h+1) u i = _ from digit_trim x hi] at fin
  omega

end Greedy.Bands

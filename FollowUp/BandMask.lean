module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.IntervalCases

/-!
# Packing periodic sets of integers

A bit position is a natural number. We use iteration by doubling so that
all copies of a period are constructed by a short sequence of shifts.
The one-way statement also applies to words wider than their stride.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

/-- A one followed by n zeroes in base two. -/
def bits (n : ℕ) : ℕ := 1 <<< n

theorem bits_eq (n : ℕ) : bits n = 2^n := Nat.one_shiftLeft n

theorem bits_pos (n : ℕ) : 0 < bits n := by rw [bits_eq]; exact Nat.pow_pos (by decide)

@[simp] theorem bits_zero : bits 0 = 1 := rfl

theorem bits_step (n : ℕ) : bits (n+1) = bits n * 2 := by
  rw [bits_eq, bits_eq, Nat.pow_succ]

theorem clear_high {n w i : ℕ} (hw : w < bits n) (hi : n ≤ i) : w.testBit i = false := by
  rw [bits_eq] at hw
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hi))

/-- Repeat w at stride n, with the exponent of the number of copies as input. -/
def grow (n w : ℕ) : ℕ → ℕ
  | 0 => w
  | f+1 =>
    let z := grow n w f
    z ||| (z <<< (n * bits f))

theorem grow_mem {n w i : ℕ} (hw : w < bits n) (f : ℕ) :
    (grow n w f).testBit i = true ↔ i < n * bits f ∧ w.testBit (i % n) = true := by
  induction f generalizing i with
  | zero =>
    simp only [grow, bits_zero, mul_one]
    by_cases h : i < n
    · simp [h,Nat.mod_eq_of_lt h]
    simp [h,clear_high hw (by omega : n ≤ i)]
  | succ f ih =>
    rw [grow, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, bits_step, ← Nat.mul_assoc]
    by_cases h : n * bits f ≤ i
    · have eq : (i - n * bits f) % n = i % n := by
        rw [← Nat.add_mul_mod_self_left (i - n * bits f) n (bits f), Nat.sub_add_cancel h]
      rw [eq]
      by_cases b : w.testBit (i % n) = true <;> simp [b]
      omega
    by_cases b : w.testBit (i % n) = true <;> simp [b] <;> omega

theorem grow_has {w i : ℕ} (h : w.testBit i = true) (n f t : ℕ) (ht : t < bits f) :
    (grow n w f).testBit (i + n*t) = true := by
  induction f generalizing t with
  | zero =>
    rw [bits_zero] at ht
    have e : t = 0 := by omega
    simpa [grow,e]
  | succ f ih =>
    rw [bits_step] at ht
    rw [grow, Nat.testBit_or, Bool.or_eq_true]
    by_cases p : t < bits f
    · exact Or.inl (ih t p)
    right
    have le : n * bits f ≤ i + n*t := by
      have := Nat.mul_le_mul_left n (show bits f ≤ t by omega)
      omega
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨le,?_⟩
    have e : i + n*t - n*bits f = i + n*(t-bits f) := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left n (show bits f ≤ t by omega)
      omega
    rw [e]
    exact ih _ (by omega)

theorem grow_block {n w f t i : ℕ} (hw : w < bits n) (ht : t < bits f) (hi : i < n) :
    (grow n w f).testBit (n*t+i) = w.testBit i := by
  have e : n*t+i < n*bits f := by
    have := Nat.mul_le_mul_left n (show t+1 ≤ bits f by omega)
    rw [Nat.mul_succ] at this
    omega
  apply Bool.eq_iff_iff.mpr
  rw [grow_mem hw,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  exact and_iff_right e

/-- Remove every position that is set in y. -/
def strip (x y : ℕ) : ℕ := x ^^^ (x &&& y)

theorem strip_mem (x y i : ℕ) :
    (strip x y).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = false := by
  rw [strip,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- Keep the first n bits, counting from zero. -/
def cutBits (n w : ℕ) : ℕ := w &&& (bits n - 1)

theorem cutBits_lt (n w : ℕ) : cutBits n w < bits n := by
  rw [cutBits,bits_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem cutBits_mem (n w i : ℕ) :
    (cutBits n w).testBit i = true ↔ i < n ∧ w.testBit i = true := by
  rw [cutBits,bits_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]

end Greedy.Bands

module

public import FollowUp.BandMask
public import Mathlib.Tactic.Ring

/-!
# Reading a vector of small integers from one natural number

The i-th digit is the block of b bits beginning at position bi.
The basic arithmetic lemma states precisely the no-carry conditions
needed for a multiply-and-add on these digits.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def digit (b w i : ℕ) : ℕ := (w >>> (b*i)) % bits b

theorem digit_lt (b w i : ℕ) : digit b w i < bits b := Nat.mod_lt _ (bits_pos b)

@[simp] theorem digit_zero (b w : ℕ) : digit b w 0 = w % bits b := by
  simp [digit]

@[simp] theorem digit_blank (b i : ℕ) : digit b 0 i = 0 := by simp [digit]

theorem digit_next (b w i : ℕ) :
    digit b w (i+1) = digit b (w / bits b) i := by
  rw [digit,digit,Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add,bits_eq,
    Nat.shiftRight_eq_div_pow w]

theorem digit_bit (b w i j : ℕ) :
    (digit b w i).testBit j = (decide (j < b) && w.testBit (b*i+j)) := by
  rw [digit,bits_eq,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem digit_eq_of_bits {b w i a : ℕ} (ha : a < bits b)
    (h : ∀ j : ℕ, j < b → w.testBit (b*i+j) = a.testBit j) : digit b w i = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases e : j < b
  · simp [e,h j e]
  simp [e,clear_high ha (by omega : b ≤ j)]

theorem digit_grow {b w i f : ℕ} (hw : w < bits b) (hi : i < bits f) :
    digit b (grow b w f) i = w :=
  digit_eq_of_bits hw (fun _ hj => grow_block hw hi hj)

theorem digit_trim {b n i : ℕ} (w : ℕ) (hi : i < n) :
    digit b (cutBits (b*n) w) i = digit b w i := by
  apply digit_eq_of_bits (digit_lt b w i)
  intro j hj
  have e : b*i+j < b*n := by
    have := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ] at this
    omega
  apply Bool.eq_iff_iff.mpr
  rw [cutBits_mem,digit_bit]
  simp [e,hj]

theorem digit_later (b w i n : ℕ) (le : n ≤ i) :
    digit b (w <<< (b*n)) i = digit b w (i-n) := by
  have e : b*i = b*n + b*(i-n) := by rw [← Nat.mul_add,Nat.add_sub_of_le le]
  rw [digit,digit,e,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]

theorem digit_earlier (b w i n : ℕ) (lt : i < n) :
    digit b (w <<< (b*n)) i = 0 := by
  apply digit_eq_of_bits (bits_pos b)
  intro j hj
  have e : b*i+j < b*n := by
    have := Nat.mul_le_mul_left b lt
    rw [Nat.mul_succ] at this
    omega
  rw [Nat.testBit_shiftLeft,Nat.zero_testBit]
  simp [show ¬ b*i+j ≥ b*n by omega]

theorem div_scaled {x a y m : ℕ} (h : x % m * a + y % m < m) :
    (x*a+y) / m = x/m*a + y/m := by
  have e : x*a+y = (x%m*a + y%m) + m*(x/m*a+y/m) := by
    calc
      _ = (x%m+m*(x/m))*a + (y%m+m*(y/m)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem digit_scaled {b x a y i : ℕ}
    (fit : ∀ j, j ≤ i → digit b x j * a + digit b y j < bits b) :
    digit b (x*a+y) i = digit b x i * a + digit b y i := by
  induction i generalizing x y with
  | zero =>
    have h := fit 0 le_rfl
    simp only [digit_zero] at h ⊢
    rw [Nat.add_mod,← Nat.mod_mul_mod x a,
      Nat.mod_add_mod,Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := fit 0 (by omega)
    simp only [digit_zero] at h
    rw [digit_next,div_scaled h,digit_next b x,digit_next b y]
    apply ih
    intro j hj
    rw [← digit_next,← digit_next]
    exact fit (j+1) (by omega)

theorem digit_add {b x y i : ℕ}
    (fit : ∀ j, j ≤ i → digit b x j + digit b y j < bits b) :
    digit b (x+y) i = digit b x i + digit b y i := by
  simpa only [mul_one] using
    (digit_scaled (b := b) (x := x) (a := 1) (y := y) (i := i) (by simpa using fit))

theorem digit_mul {b x a i : ℕ} (fit : ∀ j, j ≤ i → digit b x j * a < bits b) :
    digit b (x*a) i = digit b x i * a := by
  simpa using (digit_scaled (b := b) (x := x) (a := a) (y := 0) (i := i) (by simpa using fit))

end Greedy.Bands

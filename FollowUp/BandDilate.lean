module

public import FollowUp.BandMask
public import Mathlib.Tactic.Ring

/-!
# Dilating a periodic mask

The entry at i moves to k*i. A full round separates the two halves of
every block simultaneously. The separation invariant tracks precisely
the positions that will be read after the remaining rounds.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

/-- Select x where m is set and y elsewhere. -/
def blend (m x y : ℕ) : ℕ := (x &&& m) ||| strip y m

theorem blend_bit (m x y i : ℕ) : (blend m x y).testBit i =
    if m.testBit i then x.testBit i else y.testBit i := by
  rw [blend,strip,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide

def halves (k h u : ℕ) : ℕ := grow (2*k*h) (bits h-1) u

theorem halves_bit {k h u a b : ℕ} (ha : a < bits u) (hb : b < 2*k*h) :
    (halves k h u).testBit (2*k*h*a+b) = decide (b < h) := by
  have hw : bits h - 1 < bits (2*k*h) := by
    have p : 0 < k := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hb
    have hh : h ≤ 2*k*h := by
      simpa using Nat.mul_le_mul_right h (show 1 ≤ 2*k by omega)
    have hle : bits h ≤ bits (2*k*h) := by
      rw [bits_eq,bits_eq]
      exact Nat.pow_le_pow_right (by decide) hh
    have := bits_pos h
    omega
  rw [halves,grow_block hw ha hb,bits_eq,Nat.testBit_two_pow_sub_one]

def unpack (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, w => w
  | f+1, u, w =>
    let h := bits f
    unpack k f (u+1) (blend (halves k h u) w (w <<< ((k-1)*h)))

theorem unpack_bit {k f u a b : ℕ} (hk : 0 < k) (ha : a < bits u)
    (hb : b < bits f) (w : ℕ) :
    (unpack k f u w).testBit (k*(bits f*a+b)) = w.testBit (k*bits f*a+b) := by
  induction f generalizing u a b w with
  | zero =>
    rw [bits_zero] at hb
    have e : b = 0 := by omega
    simp [unpack,e]
  | succ f ih =>
    rw [bits_step] at hb
    rw [unpack,bits_step]
    set h := bits f
    have hh : h ≤ k*h := by simpa using Nat.mul_le_mul_right h hk
    have e : 2*k*h = 2*(k*h) := by ring
    by_cases small : b < h
    · have e₁ : h*2*a+b = h*(2*a)+b := by ring
      have e₂ : k*h*(2*a)+b = 2*k*h*a+b := by ring
      rw [e₁,ih (show 2*a < bits (u+1) by rw [bits_step]; omega) small, e₂,
        blend_bit,halves_bit ha (by omega),ite_eq_left (decide_eq_true small)]
      congr 1
      ring
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    have hc : c < h := by omega
    have e₁ : h*2*a+(h+c) = h*(2*a+1)+c := by ring
    have e₂ : k*h*(2*a+1)+c = 2*k*h*a+(k*h+c) := by ring
    rw [e₁,ih (show 2*a+1 < bits (u+1) by rw [bits_step]; omega) hc, e₂,
      blend_bit,halves_bit ha (by omega),ite_eq_right (by simp; omega),Nat.testBit_shiftLeft]
    have d : (k-1)*h ≤ 2*k*h*a+(k*h+c) := by rw [Nat.sub_mul]; omega
    rw [decide_eq_true d,Bool.true_and]
    congr 1
    rw [Nat.sub_mul,one_mul,show k*(h*2)*a = 2*k*h*a by ring]
    omega

/-- The final two masks suppress both unused lanes and all positions beyond p. -/
def dilate (k f p w : ℕ) : ℕ :=
  cutBits (k*p) (unpack k f 0 w &&& grow k 1 f)

theorem dilate_bit {k f p : ℕ} (hk : 0 < k) (hp : p ≤ bits f) (w i : ℕ) :
    (dilate k f p w).testBit (k*i) = true ↔ i < p ∧ w.testBit i = true := by
  rw [dilate,cutBits_mem,Nat.mul_lt_mul_left hk]
  by_cases hi : i < p
  · have lt := lt_of_lt_of_le hi hp
    have h := unpack_bit hk (show 0 < bits 0 by decide) lt w
    simp only [mul_zero,zero_add] at h
    have hw : 1 < bits k := by
      rw [bits_eq]
      exact Nat.one_lt_two_pow hk.ne'
    have hg := grow_block hw lt hk
    rw [Nat.add_zero] at hg
    rw [Nat.testBit_and,h,hg]
    simp
  simp [hi]

/-- Eight source periods are sufficient for windows of length at most seven.
The coverage test will reject a certificate if the tape runs out. -/
def tape (k f p w : ℕ) : ℕ := grow (k*p) (dilate k f p w) 3

theorem tape_bit {k f p : ℕ} (hk : 0 < k) (hp : p ≤ bits f) (w i : ℕ) :
    (tape k f p w).testBit (k*i) = true ↔ i < p*8 ∧ w.testBit (i % p) = true := by
  have hw : dilate k f p w < bits (k*p) := cutBits_lt _ _
  rw [tape,grow_mem hw,Nat.mul_assoc,Nat.mul_lt_mul_left hk,Nat.mul_mod_mul_left,
    dilate_bit hk hp]
  have e : bits 3 = 8 := rfl
  rw [e]
  by_cases z : p = 0
  · simp [z]
  simp [Nat.mod_lt i (show 0 < p by omega)]

end Greedy.Bands

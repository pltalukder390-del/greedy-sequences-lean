module

public import Conjectures.Progressions.Block

/-!
# Counterexample to Conjecture 2.20(b)

The vector (1,0,0,1,0,0,1) has three occupied positions, all congruent
to zero modulo three. A residue-sensitive induction gives the sharp
range [3,8] for the forbidden-value deviation. This sharp estimate
does not require the general block bounds.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP

open Shape

def triple : Shape := ⟨3,3,by decide,by decide⟩

theorem triple_value (a : ℕ → ℤ) (i : ℕ) :
    triple.form.value a i = a i + a (i+3) + a (i+6) := by
  rw [Shape.value]
  simp [triple,sum_range_succ]

variable {a : ℕ → ℤ}

private theorem dev_eq (h : triple.form.Run a) (i : ℕ) :
    triple.deviation a i = 8 - (i : ℤ) + eta a i + eta a (i+3) + eta a (i+6) := by
  rw [deviation,triple_value,eta_eq h,eta_eq h,eta_eq h]
  change _ - (↑(3:ℕ)+(1:ℤ))*_ = _
  push_cast
  ring

private theorem rank_eq (a : ℕ → ℤ) (i : ℕ) :
    triple.rank a i = 3*((i : ℤ)+1) + triple.deviation a i := by
  rw [rank,deviation,show triple.s = 3 by rfl,Nat.cast_ofNat]
  ring

private theorem early_zero (h : triple.form.Run a) {i : ℕ} (hi : i < 11) :
    eta a i = 0 := by
  have h0 := inverse h i 0
  rw [rank_eq, dev_eq h] at h0
  omega

private theorem rounding {b l r j : ℤ} (hr : 0 ≤ r ∧ r < 3)
    (hj : j = b-3+l+(r+(b+l)%3+1)/3-1) :
    3*(j+1)+(8-j%3) ≤ 3*b+r+3*l := by
  by_cases he : (r+(b+l)%3+1)/3 = 0
  · omega
  have ht : j = b+l-3 := by omega
  have hm : j%3 = (b+l)%3 := by rw [ht,Int.sub_emod]; omega
  omega

/-- Refined upper bounds at consecutive residue classes compensate exactly
for the rounding errors in the lower bound. -/
theorem triple_sharp (h : triple.form.Run a) (k : ℕ) :
    3 ≤ triple.deviation a k ∧ triple.deviation a k ≤ 8 - (k : ℤ)%3 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [dev_eq h]
    constructor
    · let b := (k : ℤ)/3
      let r := (k : ℤ)%3
      have low (l : ℕ) (hl : l ≤ 2) :
          b - 3 + l + (r+(b+l)%3+1)/3 ≤ (eta a (k+3*l) : ℤ) := by
        let w := b-3+l+(r+(b+l)%3+1)/3
        change w ≤ _
        by_contra! bad
        let j := (w-1).toNat
        have hj : (j : ℤ) = w-1 := by unfold j; omega
        have hlt : j < k := by unfold w b r at *; omega
        have hu := (ih j hlt).2
        have he : triple.rank a j ≤ (↑(k+3*l) : ℤ) := by
          rw [rank_eq]
          have ht := rounding (b := b) (l := l) (r := r) (j := j)
            (by unfold r; omega) hj
          have hk : (k : ℤ) = 3*b+r := by unfold b r; omega
          omega
        have := (inverse h _ _).mpr he
        omega
      have l₀ := low 0 (by decide)
      have l₁ := low 1 (by decide)
      have l₂ := low 2 (by decide)
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat, Nat.mul_zero,Nat.mul_one,
        Nat.add_zero, show (3:ℕ)*2 = 6 by decide] at l₀ l₁ l₂
      unfold b r at *
      omega
    · by_cases hk : k < 3
      · rw [early_zero h (by omega : k < 11),early_zero h (by omega : k+3 < 11),
          early_zero h (by omega : k+6 < 11)]
        omega
      have up (i : ℕ) (hi : k ≤ i) (hi' : i ≤ k+6) : 3*(eta a i : ℤ)+3 ≤ i := by
        by_cases he : eta a i = 0
        · omega
        have hr := (inverse h i (eta a i-1)).mp (by omega)
        have hl := rank_lb h (eta a i-1)
        rw [show triple.width = 6 by rfl] at hl
        have := (ih (eta a i-1) (by omega)).1
        rw [rank_eq] at hr
        omega
      have u₀ := up k (by omega) (by omega)
      have u₁ := up (k+3) (by omega) (by omega)
      have u₂ := up (k+6) (by omega) (by omega)
      omega

theorem triple_endpoints (h : triple.form.Run a) :
    triple.deviation a 0 = 8 ∧ triple.deviation a 6 = 3 := by
  have h0 : triple.deviation a 0 = 8 := by
    rw [dev_eq h,early_zero h (by decide),early_zero h (by decide),early_zero h (by decide)]
    decide
  have h1 : triple.deviation a 1 = 7 := by
    rw [dev_eq h,early_zero h (by decide),early_zero h (by decide),early_zero h (by decide)]
    decide
  have h12 : eta a 12 = 1 := by
    have h₀ := inverse h 12 0
    have h₁ := inverse h 12 1
    rw [rank_eq,h0] at h₀
    rw [rank_eq,h1] at h₁
    omega
  refine ⟨h0,?_⟩
  rw [dev_eq h,early_zero h (by decide),early_zero h (by decide),h12]
  decide

/-- The occupied positions fail to represent all residues, yet the
actual greedy deviations remain in a fixed interval, with both ends attained. -/
theorem counterexample_2_20_b :
    triple.s = 3 ∧ triple.width = 6 ∧ (∀ j < triple.s, (j*triple.d)%triple.s = 0) ∧
    (∃! a, triple.form.Run a) ∧
    ∀ a, triple.form.Run a →
      (∀ i, triple.form.value a i = a i + a (i+3) + a (i+6)) ∧
      (∀ i, 3 ≤ triple.form.value a i - 4*((i : ℤ)+1) ∧
             triple.form.value a i - 4*((i : ℤ)+1) ≤ 8) ∧
      triple.deviation a 0 = 8 ∧ triple.deviation a 6 = 3 := by
  refine ⟨rfl,rfl,fun j _ => by simp [triple],
    ⟨_,triple.infinite_run,fun _ ha => ha.unique triple.infinite_run⟩,fun a ha =>
    ⟨triple_value a,fun i => ?_,triple_endpoints ha⟩⟩
  obtain ⟨hl,hu⟩ := triple_sharp ha i
  unfold deviation at hl hu
  rw [show triple.s = 3 by rfl,Nat.cast_ofNat] at hl hu
  constructor <;> linarith [Int.emod_nonneg (i : ℤ) (show (3:ℤ) ≠ 0 by decide)]

end Greedy.AP

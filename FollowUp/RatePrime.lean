module

public import FollowUp.RateLayers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Prime costs and the depth of a factorial
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def smallPrimes (K : ℕ) : Finset ℕ := (Icc 1 K).filter Nat.Prime

theorem mem_smallPrimes {p K : ℕ} : p ∈ smallPrimes K ↔ p.Prime ∧ p ≤ K := by
  rw [smallPrimes, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem prime_cost (k : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, p * k.factorization p) ≤ k := by
  induction k using Nat.prime_composite_induction with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∈ S
    · rw [sum_eq_single_of_mem p h]
      · simp [hp.factorization]
      · intro q _ hq
        rw [show p.factorization q = 0 by
          by_contra hh
          exact hq (hp.eq_of_factorization_pos hh).symm, Nat.mul_zero]
    · have u : ∀ q ∈ S, p.factorization q = 0 := by
        intro q hq
        by_contra hh
        exact h ((hp.eq_of_factorization_pos hh).symm ▸ hq)
      rw [sum_eq_zero fun q hq => by rw [u q hq, Nat.mul_zero]]
      exact Nat.zero_le _
  | composite a ha ia b hb ib =>
    simp only [Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      add_apply, Nat.mul_add, sum_add_distrib]
    apply (Nat.add_le_add ia ib).trans
    nlinarith

theorem factorial_depth {p : ℕ} (hp : p.Prime) (K : ℕ) :
    K / p ≤ K.factorial.factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x),
      ← Nat.card_multiples K p]
  let S := (range K).filter fun e => p ∣ e+1
  calc
    _ = ∑ _ ∈ S, (1:ℕ) := by simp [S]
    _ ≤ ∑ e ∈ S, (e+1).factorization p := by
      exact sum_le_sum fun e he =>
        hp.factorization_pos_of_dvd (Nat.succ_ne_zero e) (mem_filter.mp he).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

def centre (n K : ℕ) : ℕ := K.factorial ^ (16*n^2)

theorem centre_pos (n K : ℕ) : 0 < centre n K :=
  Nat.pow_pos (Nat.factorial_pos _)

theorem twice_divisor {p K : ℕ} (hp : 0 < p) (hk : p ≤ K) :
    K ≤ 2 * (p * (K/p)) := by
  have ha := Nat.mod_add_div K p
  have hb := Nat.mod_lt K hp
  have hc : 1 ≤ K/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hk)
  have hd := Nat.mul_le_mul_left p hc
  omega

theorem centre_depth {p K : ℕ} (hp : p ∈ smallPrimes K) (n : ℕ) :
    8*n*(n*K) ≤ p*(centre n K).factorization p := by
  obtain ⟨pp,hpK⟩ := mem_smallPrimes.mp hp
  have d := (twice_divisor pp.pos hpK).trans
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p (factorial_depth pp K)))
  rw [centre, Nat.factorization_pow, smul_apply, smul_eq_mul]
  calc
    _ = 8*n^2*K := by ring
    _ ≤ _ := Nat.mul_le_mul_left (8*n^2) d
    _ = _ := by ring

theorem centre_buffer {n K p : ℕ} (hn : 1 ≤ n) (hp : p ∈ smallPrimes K) :
    n ≤ (centre n K).factorization p ∧
    7*n*(n*K) ≤ p*((centre n K).factorization p - n) := by
  have d := centre_depth hp n
  obtain ⟨pp,hpK⟩ := mem_smallPrimes.mp hp
  have h := Nat.mul_le_mul_right n hpK
  have u := Nat.mul_le_mul_right (n*K) hn
  rw [Nat.mul_comm K n] at h
  rw [Nat.mul_sub]
  have m : p*n + 7*n*(n*K) ≤ p*(centre n K).factorization p := by nlinarith only [d,h,u]
  exact ⟨(Nat.mul_le_mul_left_iff pp.pos).mp (by omega), by omega⟩

end Greedy.Rates

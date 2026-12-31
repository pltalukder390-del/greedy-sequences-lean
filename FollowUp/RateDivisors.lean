module

public import FollowUp.RatePrime

/-!
# The inner divisors are stable under all short dilations
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def divBox (Q : ℕ) : Finset ℕ := (Icc 1 (Q^2)).filter fun g => g ∣ Q^2

def innerBox (n K Q : ℕ) : Finset ℕ :=
  (divBox Q).filter fun g => ∀ p ∈ smallPrimes K,
    n ≤ g.factorization p ∧ g.factorization p + n ≤ 2*Q.factorization p

theorem mem_divBox {Q g : ℕ} (hq : 0 < Q) : g ∈ divBox Q ↔ g ∣ Q^2 := by
  have h2 := Nat.pow_pos (n:=2) hq
  rw [divBox, mem_filter, mem_Icc]
  exact ⟨fun h => h.2,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h h2, Nat.le_of_dvd h2 h⟩,h⟩⟩

theorem divBox_bounds {g Q : ℕ} (hg : g ∈ divBox Q) :
    0 < g ∧ g ≤ Q^2 := mem_Icc.mp (mem_filter.mp hg).1

theorem mem_innerBox {n K Q g : ℕ} :
    g ∈ innerBox n K Q ↔ g ∈ divBox Q ∧ ∀ p ∈ smallPrimes K,
      n ≤ g.factorization p ∧ g.factorization p + n ≤ 2*Q.factorization p := mem_filter

theorem divBox_iff {Q g : ℕ} (hq : 0 < Q) (hg : 0 < g) :
    g ∈ divBox Q ↔ ∀ p : ℕ, p.Prime → g.factorization p ≤ 2*Q.factorization p := by
  rw [mem_divBox hq, ← Nat.factorization_prime_le_iff_dvd hg.ne' (Nat.pow_pos hq).ne',
    Nat.factorization_pow]
  simp only [smul_apply, smul_eq_mul]

theorem short_factor {p k n K : ℕ} (hk : k ≤ K) (kn : K = 2^n) (pp : p.Prime) :
    k.factorization p ≤ n := by
  apply Nat.factorization_le_of_le_pow
  rw [kn] at hk
  exact hk.trans (Nat.pow_le_pow_left pp.two_le n)

theorem divBox_up {Q n K g : ℕ} (hq : 0 < Q) (kn : K = 2^n)
    (hg : g ∈ innerBox n K Q) (k : ℕ) (pk : 1 ≤ k) (hk : k ≤ K) :
    k*g ∈ divBox Q := by
  obtain ⟨h₁,h₂⟩ := mem_innerBox.mp hg
  have pg := (divBox_bounds h₁).1
  apply (divBox_iff hq (Nat.mul_pos pk pg)).mpr
  intro p pp
  rw [Nat.factorization_mul (by omega) pg.ne', add_apply]
  by_cases h : p ≤ K
  · have a := (h₂ p (mem_smallPrimes.mpr ⟨pp,h⟩)).2
    have b := short_factor hk kn pp
    omega
  · rw [Nat.factorization_eq_zero_of_lt (by omega : k < p), Nat.zero_add]
    exact (divBox_iff hq pg).mp h₁ p pp

theorem divBox_down {Q n K a : ℕ} (hq : 0 < Q) (kn : K = 2^n)
    (ha : a ∈ innerBox n K Q) (k : ℕ) (pk : 1 ≤ k) (hk : k ≤ K) :
    ∃ g ∈ divBox Q, a = k*g := by
  obtain ⟨h₁,h₂⟩ := mem_innerBox.mp ha
  have pa := (divBox_bounds h₁).1
  have d : k ∣ a := by
    apply (Nat.factorization_prime_le_iff_dvd (by omega) pa.ne').mp
    intro p pp
    by_cases h : p ≤ K
    · exact (short_factor hk kn pp).trans (h₂ p (mem_smallPrimes.mpr ⟨pp,h⟩)).1
    · rw [Nat.factorization_eq_zero_of_lt (by omega : k < p)]
      exact Nat.zero_le _
  refine ⟨a/k, (mem_divBox hq).mpr ?_, (Nat.mul_div_cancel' d).symm⟩
  exact (Nat.div_dvd_of_dvd d).trans ((mem_divBox hq).mp h₁)

end Greedy.Rates

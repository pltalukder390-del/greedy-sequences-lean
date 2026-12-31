module

public import FollowUp.MultiplierCounts

/-!
# Density and the power-of-two exception

For t ≥ 2 put b = 2t. If L is the number of odd digits below b
not relatively prime to t, the natural density of admissible positive
multipliers is L/(b-1). This is zero exactly for t a power of two.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Dilations
open Spectral
variable {t : ℕ}

theorem no_good_pow {e r : ℕ} : ¬ Good (2^e) r := by
  rintro ⟨odd,no⟩
  have co : Nat.Coprime 2 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,odd]
    decide
  exact no (co.symm.pow_right e)

theorem binary_case (e m : ℕ) :
    Admissible (2^e) m ↔ ∃ j : ℕ, m = radix (2^e)^j := by
  constructor
  · rintro ⟨j,d,eq,good⟩
    rcases good with rfl|odd
    · exact ⟨j,by simpa using eq⟩
    exact (no_good_pow odd).elim
  rintro ⟨j,rfl⟩
  exact ⟨j,1,by rw [mul_one],Or.inl rfl⟩

theorem zero_rich (ht : 2 ≤ t) : rich t = 0 ↔ ∃ e : ℕ, t = 2^e := by
  constructor
  · intro z
    obtain ⟨e,d,hd,odd,eq⟩ := remove_base (b := 2) (by decide) (by omega : 0 < t)
    by_cases one : d = 1
    · exact ⟨e,by simpa [one] using eq⟩
    have div : d ∣ t := ⟨2^e,eq.trans (mul_comm _ _)⟩
    have small := Nat.le_of_dvd (by omega : 0 < t) div
    have co : ¬ d.Coprime t := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left div]
      exact one
    have good : Good t d := ⟨by omega,co⟩
    have pos : 0 < rich t := by
      unfold rich
      rw [sum_boole]
      have ne : ((range (radix t)).filter (Good t)).Nonempty :=
        ⟨d,mem_filter.mpr ⟨mem_range.mpr (by unfold radix; omega),good⟩⟩
      exact Int.ofNat_lt.mpr (card_pos.mpr ne)
    omega
  rintro ⟨e,rfl⟩
  unfold rich
  exact sum_eq_zero (fun _ _ => ite_eq_right no_good_pow)

theorem square_lt_radix_pow (ht : 2 ≤ t) (k : ℕ) : (k+1)^2 ≤ radix t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have dbl := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 2
    rw [mul_pow] at dbl
    rw [pow_succ' (radix t)]
    exact dbl.trans (Nat.mul_le_mul (base_lb ht) ih)

/-- A denominator-cleared formulation of the density limit. -/
theorem multiplier_density (ht : 2 ≤ t) :
    ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (K:ℤ)*|((radix t:ℤ)-1)*amount t n-rich t*n| ≤ n := by
  intro K _
  let b := radix t
  have lb : 4 ≤ b := base_lb ht
  refine ⟨b^(K*b^2),fun n hn => ?_⟩
  let k := Nat.log b n
  have pn : 0 < n := (Nat.pow_pos (by omega : 0 < b)).trans_le hn
  have big : K*b^2 ≤ k := Nat.le_log_of_pow_le (by omega) hn
  have low : b^k ≤ n := Nat.pow_log_le_self b pn.ne'
  have top : n < b^(k+1) := Nat.lt_pow_of_log_lt (by omega) (by unfold k; omega)
  have bound : K*((k+1)*b^2) ≤ n := by
    calc
      _ = K*b^2*(k+1) := by ring
      _ ≤ (k+1)*(k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = (k+1)^2 := (sq _).symm
      _ ≤ b^k := square_lt_radix_pow ht k
      _ ≤ n := low
  have up := count_bound ht (k+1) n top
  have cast := Int.ofNat_le.mpr bound
  push_cast at cast up
  exact (mul_le_mul_of_nonneg_left up (Int.natCast_nonneg K)).trans cast

end Greedy.Dilations

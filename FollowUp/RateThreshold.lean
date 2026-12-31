module

public import FollowUp.RateCompare
public import FollowUp.RateSmooth

/-!
# Explicit endpoint threshold for transferring an admissible set
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def cutoff (n : ℕ) := 2^(100*n^3*2^n)

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := Nat.pow_pos (by decide)

theorem grid_power {K : ℕ} (hk : 4 ≤ K) :
    4*K^4*(1+K^2)^K ≤ K^(8*K) := by
  have pk : 0 < K := by omega
  have h : 1+K^2 ≤ K^3 := by
    have a := Nat.mul_le_mul_right (K^2) hk
    have b := Nat.pow_pos (n:=2) pk
    nlinarith only [a,b]
  calc
    _ ≤ K*K^4*(K^3)^K := Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) (Nat.pow_le_pow_left h K)
    _ = K^(5+3*K) := by rw [Nat.pow_add, Nat.pow_mul];ring
    _ ≤ _ := Nat.pow_le_pow_right pk (by omega)

theorem threshold_le {n K : ℕ} (hn : 2 ≤ n) (kn : K = 2^n) :
    thresholdSize (divisorBox n K).G K ≤ cutoff n := by
  have hk : 4 ≤ K := by rw [kn]; exact Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) hn
  let G := (divisorBox n K).G
  have u : 2*n ≤ n^3 := by
    have v := Nat.pow_le_pow_left hn 2
    nlinarith only [Nat.mul_le_mul_right n v, Nat.zero_le n]
  calc
    _ = G^3 * (4*K^4*(1+K^2)^K) := by unfold thresholdSize width; dsimp [G];ring
    _ ≤ (2^(32*n^3*K))^3 * K^(8*K) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (divisorBox_size kn) _) (grid_power hk)
    _ = 2^(32*n^3*K*3 + n*(8*K)) := by
      rw [Nat.pow_add, Nat.pow_mul 2 (32*n^3*K) 3, Nat.pow_mul 2 n, ← kn]
    _ ≤ 2^(100*n^3*K) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [Nat.mul_le_mul_right K u]
    _ = cutoff n := by rw [kn, cutoff]

theorem transfer {n N M : ℕ} {A : Finset ℕ} (hn : 2 ≤ n)
    (bn : cutoff n ≤ N) (bm : cutoff n ≤ M)
    (sub : A ⊆ Icc 1 N) (free : ConsecutiveSumFree A) :
    ∃ D ⊆ Icc 1 M, ConsecutiveSumFree D ∧
      2^n*M*A.card ≤ 2^n*N*D.card + 15*N*M := by
  have t := threshold_le hn rfl
  exact (smooth_divisors hn rfl).compare (by omega) rfl (t.trans bn) (t.trans bm) sub free

end Greedy.Rates

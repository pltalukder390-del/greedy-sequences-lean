module

public import FollowUp.RateTails

/-!
# Construction of a smooth multiplier box
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def divisorBox (n K : ℕ) : Box where
  F := divBox (centre n K)
  I := innerBox n K (centre n K)
  w := weight K (n*K) (centre n K)
  G := (centre n K)^2

theorem smooth_divisors {n K : ℕ} (hn : 2 ≤ n) (kn : K = 2^n) :
    Smooth (divisorBox n K) K (n*K) := by
  have hq := centre_pos n K
  have pk : 0 < K := kn.symm ▸ Nat.pow_pos (by decide)
  have pl := Nat.mul_pos (by omega : 0 < n) pk
  constructor
  · apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨1, (mem_divBox hq).mpr (one_dvd _), tickets_pos pl _ _⟩
  · exact Nat.pow_pos hq
  · exact fun _ hg => divBox_bounds hg
  · exact filter_subset _ _
  · exact walls_small (by omega) kn rfl
  · exact fun _ hg => divBox_up hq kn hg
  · exact fun _ ha => divBox_down hq kn ha
  · intro g hg k p hk hkg
    have close := energy_mul p (divBox_bounds hg).1 K (centre n K)
    exact tickets_close (energy_le hq hg K) (energy_le hq hkg K)
      close.2 close.1 (Nat.mul_le_mul hn hk)

theorem divisorBox_size {n K : ℕ} (kn : K = 2^n) :
    (divisorBox n K).G ≤ 2^(32*n^3*K) := by
  change (K.factorial^(16*n^2))^2 ≤ _
  calc
    _ ≤ ((K^K)^(16*n^2))^2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.factorial_le_pow K) _) _
    _ = (((2^n)^K)^(16*n^2))^2 := by rw [kn]
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul];congr 1;ring

end Greedy.Rates

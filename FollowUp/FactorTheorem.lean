module

public import FollowUp.FactorUpper
public import FollowUp.PowerGrowth

/-!
# Nonautomaticity by factor complexity alone

A second route, independent of the distinguishing suffix construction.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Factors

theorem Pair.nonautomatic_by_growth {p q : ℕ} {a : ℕ → ℤ} (h : Pair p q a)
    (hp : ¬ p ∣ q) (hq : ¬ q ∣ p) (b : ℕ) : ¬ Automatic b (fun x => Occurs a x) := by
  intro aut
  obtain ⟨K,up⟩ := automatic_linear aut
  obtain ⟨n,low⟩ := h.superlinear hp hq K
  exact (not_lt_of_ge (up (n+1) (by omega))) (low _ (by omega))

theorem sample_power {a : ℕ → ℤ} (h : Pair 3 5 a)
    (n : ℕ) (len : 180 ≤ n) :
    n^3 ≤ 216^2*180*(count (fun x => Occurs a x) n)^2 := by
  simpa only [pow_one] using h.power_bound (u := 1) (v := 2) (by decide)
    (by decide) (by decide) (by decide) (by omega) len

end Greedy.TwoScales

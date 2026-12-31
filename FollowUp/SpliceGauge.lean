module

public import FollowUp.SpliceTheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A finite criterion with any prescribed initial segment
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter Topology

theorem gauge_forward {g : ℕ → ℝ}
    (h : Tendsto (fun N => peak N / g N) atTop (𝓝 0))
    {a : ℕ → ℕ} (v : ListValid a) :
    Tendsto (fun N => partialMass (Set.range a) N / g N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply (Metric.tendsto_nhds.mp h ε he).mono
  intro n h'
  simp only [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (peak_nonneg n)] at h' ⊢
  rw [abs_of_nonneg (show 0 ≤ partialMass (Set.range a) n from recSum_nonneg _)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (mass_le_peak v.asSet n) (abs_nonneg _)) h'

theorem ratio_quarter {D : Set ℕ} {N : ℕ} (h : 1/4 < ratio D N) :
    peak N ≤ 4 * partialMass D N := by
  have ht := peak_nonneg N
  rcases ht.eq_or_lt with eq|lt
  · have z := (show 0 ≤ partialMass D N from recSum_nonneg _)
    linarith only [eq,z]
  unfold ratio at h
  have := (lt_div_iff₀ lt).mp h
  linarith only [this]

theorem gauge_iff {P : Finset ℕ} (p : Seed P) (g : ℕ → ℝ) :
    Tendsto (fun N => peak N / g N) atTop (𝓝 0) ↔
    ∀ a, ListValid a → segment (Set.range a) (total P) = P →
      Tendsto (fun N => partialMass (Set.range a) N / g N) atTop (𝓝 0) := by
  constructor
  · exact fun h _ v _ => gauge_forward h v
  intro all
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra bad
  have often : ∃ᶠ N in atTop, ¬dist (peak N / g N) 0 < ε := not_eventually.mp bad
  obtain ⟨X,hx,far⟩ := frequently_iff_seq_forall.mp often
  obtain ⟨a,v,s,f⟩ := frequent_fraction p X hx
  have close := hx.eventually (Metric.tendsto_nhds.mp (all a v s) (ε/4) (by positivity))
  obtain ⟨m,hm,small⟩ := ((f (1/4) (by norm_num)).and_eventually close).exists
  apply far m
  simp only [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (peak_nonneg (X m))] at small ⊢
  rw [abs_of_nonneg (show 0 ≤ partialMass (Set.range a) (X m) from recSum_nonneg _)] at small
  have le := div_le_div_of_nonneg_right (ratio_quarter hm) (abs_nonneg (g (X m)))
  rw [mul_div_assoc] at le
  linarith only [small,le]

theorem logarithmic_criterion :
    Tendsto (fun N => peak N / Real.log N) atTop (𝓝 0) ↔
    ∀ a, ListValid a → a 0 = 1 →
      Tendsto (fun N => partialMass (Set.range a) N / Real.log N) atTop (𝓝 0) := by
  constructor
  · exact fun h _ v _ => gauge_forward h v
  intro h
  apply (gauge_iff seed_one (fun N => Real.log N)).mpr
  exact fun a v s => h a v (starts_at_one v s)

end Greedy.Splice

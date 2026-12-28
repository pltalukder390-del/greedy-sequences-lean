module

public import Conjectures.Unit.Backward
public import Conjectures.Unit.Bounded

/-!
# The complete two-coefficient case of Conjecture 1.20

The full conjecture concerns all lengths. The hypotheses and quantifiers
below spell out which cases are covered.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy

namespace Form

/-- Every two-term form in the book with sum one survives and has
eventually periodic gaps, with no sign constraint on the first coefficient. -/
theorem unit_pairs (F : Form) (hd : F.d = 1) (hc : F.c 0 ≠ 0) (hs : F.slope = 1) :
    (∃! a, F.Run a) ∧
      ∀ a, F.Run a → (∀ i, a (i+1)-a i ≤ F.unitGap) ∧ PeriodicGaps a := by
  have hl : F.last ≠ 1 := by
    have he : F.c 0 + F.last = 1 := by simpa [slope,hd] using hs
    omega
  have hr := F.survives_of_last hl
  exact ⟨⟨_,hr,fun _ h => h.unique hr⟩,fun _ h =>
    unit_periodic h hs (.inl ⟨0,by omega,fun j hj hne => by omega⟩)⟩

/-- In particular the residue condition is automatic for a final
coefficient of either sign and absolute value one. -/
theorem unit_last (F : Form) (hd : 0 < F.d) (hs : F.slope = 1)
    (hl : |F.last| = 1) {a : ℕ → ℤ} (h : F.Run a) :
    (∀ i, a (i+1)-a i ≤ F.unitGap) ∧ PeriodicGaps a := by
  apply unit_periodic h hs
  left
  refine ⟨0,hd,fun j _ _ => ?_⟩
  rw [← abs_dvd,hl]
  exact one_dvd _

end Form

namespace Unit

/-- Section 6.9, Question 1 for the entire backward pair family.
The sharper gap bound p requires no counting estimate. -/
theorem backward_periodic (p : ℤ) (hp : 2 ≤ p) :
    (∃! a, (backward p hp).Run a) ∧
    ∀ a, (backward p hp).Run a →
      (∀ i, a (i+1)-a i ≤ p) ∧ PeriodicGaps a := by
  have h := backward_infinite hp
  exact ⟨⟨_,h,fun _ h' => h'.unique h⟩,fun _ ha =>
    ⟨backward_gaps ha,
      Form.eventually_periodic_of_bounded ha (backward_sum p hp) (backward_gaps ha)⟩⟩

end Unit
end Greedy

module

public import FollowUp.StairSaturate

/-!
# Staircase alternatives for the actual greedy continuation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def trial (a : ℕ → ℕ) (s d N : ℕ) : ℕ :=
  max (critical s d) ((range (N+1)).sup (gap a))

variable {s d c N : ℕ} {a b f : ℕ → ℕ}

theorem Run.trial_iff (h : Run s d c b a) (e : a N = c) :
    Bounded a ↔ ∀ i, gap a i ≤ trial a s d N := by
  refine ⟨?_,fun g => ⟨_,g⟩⟩
  intro bd i
  rcases le_or_gt i N with g|g
  · exact le_max_of_le_right (le_sup (f := gap a) (mem_range.mpr (by omega)))
  exact le_max_of_le_left (h.bounded_iff.mp bd _ (e ▸ h.inc g))

/-- The two practical certificates are mutually exclusive and exhaustive. -/
theorem Run.certificates (h : Run s d c b a) (e : a N = c) :
    let B := trial a s d N
    let R := radius d c B
    (Bounded a ↔ ∃ T, 0 < T ∧ Repeated a s R T ∧
      ∀ j, a j+B < s*T+R → gap a j ≤ B) ∧
    (¬Bounded a ↔ ∃ j < cutoff s d c B, B < gap a j) := by
  dsimp only
  constructor
  · exact (h.trial_iff e).trans (h.band_iff _)
  rw [h.trial_iff e,h.universal_test]
  push Not
  rfl

theorem greedy_staircase (sh : Shape s d b) (seed : Seed N f) (ok : Valid s b f N) :
    let a := sequence s N b f
    let c := f N
    GreedyList s N b f a ∧ (∀ n ≥ N, Valid s b a n) ∧
    (Bounded a ↔ pass a s d c = true) ∧
    ((∃ q, Automatic q (Hit a)) ↔ Bounded a) ∧
    (Bounded a ↔ Automatic s (Hit a)) ∧
    (Bounded a ↔ ∀ i, N < i → gap a i ≤ critical s d) ∧
    (¬Bounded a → RootPeaks a ∧ ∀ q, ¬Automatic q (Hit a)) := by
  have u := generate s N b f
  have h := u.run sh seed
  refine ⟨u,fun n l => u.valid sh seed ok l,h.finite_test,h.some_base.trans h.finite_test.symm,
    h.automatic_iff.symm,?_,fun t => ⟨h.peak_order t,h.no_base t⟩⟩
  simp only [h.bounded_iff,← u.agree N le_rfl,h.inc.lt_iff_lt]

end Greedy.Stair

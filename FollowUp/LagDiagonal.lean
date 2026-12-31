module

public import FollowUp.LagThree
public import FollowUp.LagSize

/-!
# Exact state counts for the diagonal in Thanh's Observation 3.13
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

/-- Exact size for every lag from one through the base. -/
def diagonalCount (t d : ℕ) :=
  if d=1 then 3 else if d=2 then 6 else if d<2*t then 7 else if t=2 then 11 else 10

theorem Law.diagonal {t d : ℕ} {a : ℕ → ℤ} (p : Law t t d a) (pt : 2 ≤ t)
    (bound : d ≤ 2*t) : Minimal a (2*t) (diagonalCount t d) := by
  have h := p.lag
  by_cases hd : d=1
  · subst d
    exact p.adjacent
  rcases bound.eq_or_lt with h₀|h₀
  · have g := p.critical pt h₀
    simpa only [diagonalCount,ite_eq_right hd,ite_eq_right (show d≠2 by omega),
      ite_eq_right (show ¬d<2*t by omega)] using g
  have w : d=2*(d/2)+parity false ∨ d=2*(d/2)+parity true := by simp [parity]; omega
  rw [diagonalCount,ite_eq_right hd,ite_eq_left h₀]
  rcases w with g|g <;> exact p.under (by omega) (by omega) g

theorem diagonal {t d : ℕ} (pt : 2 ≤ t) (pd : 0 < d) (bound : d ≤ 2*t) :
    let F := form t t d (by omega)
    (∃! a, F.Run a) ∧
      ∀ a, F.Run a → (∀ i, F.value a i = (t:ℤ)*(a i+a (i+d))) ∧
        Minimal a (2*t) (diagonalCount t d) := by
  have hp : 0 < t := by omega
  refine ⟨existence hp hp pd,fun a h => ⟨?_,(rule hp hp pd h).diagonal pt bound⟩⟩
  intro i
  rw [value hp pd]
  ring

end Greedy.Lag

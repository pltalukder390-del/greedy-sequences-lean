module

public import FollowUp.CoincidenceHead

/-!
# The first gap of a forward target and the isolated small case
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- A forward target has a long first gap, for either parity. -/
abbrev Ahead (h : ℕ) (hh : 0 < h) := front (h : ℤ) (by omega)

variable {h i : ℕ} {hh : 0 < h} {a : ℕ → ℤ} {z : ℤ}

theorem front_start (s : (Ahead h hh).Run a) : a 0 = 1 :=
  by simpa using s.init 0 (show 0 < 1 by decide)

theorem front_try (s : (Ahead h hh).Run a) (lo : a i < z)
    (fresh : ∀ j < i, (Ahead h hh).value a j ≠ z) : a (i+1) ≤ z := by
  apply s.least i z
  · simpa [Ahead,front] using lo
  have lt := mul_pos (show 0 < (h : ℤ) by omega) (sub_pos.mpr lo)
  refine ⟨fresh,?_,?_⟩
  · rw [front_trial]; omega
  intro j hj
  rw [front_trial]
  have := s.inc.monotone (show j ≤ i by change j < i+1 at hj; omega)
  omega

theorem front_initial (s : (Ahead h hh).Run a) (bound : i ≤ h) :
    a i = (i : ℤ)+1 := by
  induction i with
  | zero => simpa using front_start s
  | succ i ih =>
    have prev := ih (by omega)
    have lower := s.growth (i+1)
    have upper : a (i+1) ≤ a i+1 := by
      apply front_try s (by omega)
      intro j _
      rw [front_value]
      have := s.growth (j+1)
      have lt := s.inc (show j < j+1 by omega)
      have := le_mul_of_one_le_right (by omega : 0 ≤ (h : ℤ))
        (show 1 ≤ a (j+1)-a j by omega)
      omega
    omega

theorem first_forward (s : (Ahead h hh).Run a) (i : ℕ) (hi : i < h) :
    (Ahead h hh).value a i = (h : ℤ)+i+2 := by
  rw [front_value,front_initial s (i := i+1) (by omega),front_initial s (i := i) (by omega)]
  push_cast
  ring

theorem long_gap (s : (Ahead h hh).Run a) : a (h+1) = 2*(h : ℤ)+2 := by
  have e := front_initial s (le_refl h)
  have l := s.inc (show h < h+1 by omega)
  apply le_antisymm
  · apply front_try s (by omega)
    intro j hj
    rw [first_forward s j hj]
    omega
  by_contra! low
  let j := (a (h+1)-h-2).toNat
  apply s.avoids j (h+1)
  rw [first_forward s j (by dsimp [j]; omega)]
  dsimp [j]
  omega

theorem two_exception (s : (Ahead 2 (by decide)).Run a) :
    (∃ i, a i = 8 ∧ a (i+1) = 11) ∧ a 1 = 2 := by
  have a1 : a 1 = 2 := front_initial s (by decide)
  have a2 : a 2 = 3 := front_initial s (by decide)
  have a3 : a 3 = 6 := long_gap s
  have v0 : (Ahead 2 (by decide)).value a 0 = 4 := first_forward s 0 (by decide)
  have v1 : (Ahead 2 (by decide)).value a 1 = 5 := first_forward s 1 (by decide)
  have v2 : (Ahead 2 (by decide)).value a 2 = 12 := by
    rw [front_value,show (2:ℕ)+1=3 from rfl,a3,a2]; decide
  have a4 : a 4 = 7 := by
    have := s.inc (show 3 < 4 by decide)
    have hi : a 4 ≤ 7 := by
      apply front_try s (by omega)
      intro j l
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
    omega
  have v3 : (Ahead 2 (by decide)).value a 3 = 9 := by
    rw [front_value,show (3:ℕ)+1=4 from rfl,a4,a3]; decide
  have a5 : a 5 = 8 := by
    have := s.inc (show 4 < 5 by decide)
    have hi : a 5 ≤ 8 := by
      apply front_try s (by omega)
      intro j l
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> omega
    omega
  have v4 : (Ahead 2 (by decide)).value a 4 = 10 := by
    rw [front_value,show (4:ℕ)+1=5 from rfl,a5,a4]; decide
  refine ⟨⟨5,a5,?_⟩,a1⟩
  change a 6 = 11
  have hi : a 6 ≤ 11 := by
    apply front_try s (by omega)
    intro j l
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  have := s.inc (show 5 < 6 by decide)
  have := s.avoids 3 6
  have := s.avoids 4 6
  omega

end Greedy.Coincidence

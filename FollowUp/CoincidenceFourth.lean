module

public import FollowUp.CoincidenceAlternation

/-!
# The two obstructions to a competing backward coefficient
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

variable {h j : ℕ} {hh : 0 < h} {a : ℕ → ℤ} {x : ℤ}

/-- At the fourth stretch, fourfold spacing is forced by the first three. -/
theorem gap_four (s : (Target h hh).Run a) (m : h%4 = 0) (hx : Occurs a x)
    (lo : 3*(h : ℤ)+1 ≤ x) (hi : x ≤ 4*h) (res : (x-3*h)%4 = 1) : Move a x 4 := by
  apply four_move s hx
  · exact pair_point s (by omega) (by omega) (by omega) (by omega)
  · exact odd_offset s (by omega) (by omega) (by omega)
  · exact first_block s (by omega) (by omega)
  exact nonpos s (by omega)

theorem fourth (s : (Target h hh).Run a) (m : h%4 = 0) (b : 4*j ≤ h) :
    Occurs a (3*(h : ℤ)+1+4*j) := by
  induction j with
  | zero => exact pair_point s (by omega) (by omega) (by omega) (by omega)
  | succ j ih =>
    have step := gap_four s m (ih (by omega)) (by omega) (by omega) (by omega)
    rw [show 3*(h : ℤ)+1+4*↑(j+1) = 3*(h : ℤ)+1+4*j+4 by omega]
    exact step.finish

theorem gap_five (s : (Target h hh).Run a) (m : h%4 = 0) :
    Move a (4*(h : ℤ)+1) 5 := by
  have w := fourth s (j := h/4) m (by omega)
  rw [show 3*(h : ℤ)+1+4*↑(h/4) = 4*(h : ℤ)+1 by omega] at w
  apply move s w (by omega) (nonpos s (by omega))
  intro k l r
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl
  · exact pair_point s (by omega) (by omega) (by omega) (by omega)
  · exact odd_offset s (by omega) (by omega) (by omega)
  · exact first_block s (by omega) (by omega)
  exact first_block s (by omega) (by omega)

theorem fourth_point (s : (Target h hh).Run a) (m : h%4 = 0) :
    Occurs a (3*(h : ℤ)+5) := by
  have step := fourth s (j := 1) m (by omega)
  rwa [show 3*(h : ℤ)+1+4*↑(1 : ℕ) = 3*(h : ℤ)+5 by omega] at step

theorem fourth_omit (s : (Target h hh).Run a) (m : h%4 = 0)
    (lo : 3*(h : ℤ)+5 < x) (hi : x < 3*h+9) : ¬Occurs a x := by
  by_cases small : h = 4
  · exact (gap_five s m).omit s.inc (by omega) (by omega)
  exact (gap_four s m (fourth_point s m) (by omega) (by omega) (by omega)).omit
    s.inc lo (by omega)

theorem four_unit (s : (Target h hh).Run a) (m : h%4 = 0) :
    Move a (4*(h : ℤ)+7) 1 := by
  have a6 := (gap_five s m).finish
  have a7 := (one_move s a6 (fourth_omit s m (by omega) (by omega))).finish
  rw [show 4*(h : ℤ)+1+5+1 = 4*(h : ℤ)+7 by omega] at a7
  exact one_move s a7 (fourth_omit s m (by omega) (by omega))

/-- Each competing backward coefficient is disproved by one unit edge. -/
theorem unit_witness (s : (Target h hh).Run a) {c : ℤ}
    (range : c = (h : ℤ)+1 ∨ c = (h : ℤ)+2) :
    ∃ x : ℤ, x+1 ≤ 4*(h : ℤ)+8 ∧ Move a x 1 ∧ Occurs a (x-c) := by
  by_cases odd : h%2 = 1
  · exact ⟨_,by omega,odd_end s odd,first_block s (by omega) (by omega)⟩
  have ev : h%2 = 0 := by omega
  rcases range with rfl|rfl
  · exact ⟨_,by omega,even_unit s ev,odd_offset s (by omega) (by omega) (by omega)⟩
  by_cases two : h%4 = 2
  · exact ⟨_,by omega,two_unit s two,odd_offset s (by omega) (by omega) (by omega)⟩
  have m : h%4 = 0 := by omega
  refine ⟨_,by omega,four_unit s m,?_⟩
  rw [show 4*(h : ℤ)+7-(↑h+2) = 3*h+5 by omega]
  exact fourth_point s m

end Greedy.Coincidence

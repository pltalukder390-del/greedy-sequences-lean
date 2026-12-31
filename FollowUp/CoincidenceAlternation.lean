module

public import FollowUp.CoincidenceMove

/-!
# The alternating part and the first block of consecutive pairs
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

variable {h j : ℕ} {hh : 0 < h} {a : ℕ → ℤ} {x : ℤ}

theorem alt_step (s : (Target h hh).Run a)
    (hx : Occurs a x) (lo : (h : ℤ)+1 ≤ x) (hi : x ≤ 2*h) : Move a x 2 :=
  two_move s hx (first_block s (by omega) (by omega)) (nonpos s (by omega))

theorem alternate (s : (Target h hh).Run a) (b : 2*j ≤ h+1) :
    Occurs a ((h : ℤ)+1+2*j) := by
  induction j with
  | zero => exact first_block s (by omega) (by omega)
  | succ j ih =>
    have step := alt_step s (ih (by omega)) (by omega) (by omega)
    rw [show (h : ℤ)+1+2*↑(j+1) = (h : ℤ)+1+2*j+2 by omega]
    exact step.finish

theorem odd_offset (s : (Target h hh).Run a) (lo : (h : ℤ)+1 ≤ x) (hi : x ≤ 2*h+2)
    (odd : (x-h)%2 = 1) : Occurs a x := by
  have w := alternate s (j := ((x-h-1)/2).toNat) (by omega)
  rwa [show (h : ℤ)+1+2*↑((x-h-1)/2).toNat = x by omega] at w

theorem even_offset (s : (Target h hh).Run a) (lo : (h : ℤ)+2 ≤ x) (hi : x ≤ 2*h+1)
    (even : (x-h)%2 = 0) : ¬ Occurs a x := by
  have r := odd_offset s (x := x-1) (by omega) (by omega) (by omega)
  exact (alt_step s r (by omega) (by omega)).omit s.inc (by omega) (by omega)

theorem odd_end (s : (Target h hh).Run a) (odd : h%2 = 1) :
    Move a (2*(h : ℤ)+2) 1 := by
  apply one_move s
  · exact odd_offset s (by omega) (by omega) (by omega)
  exact even_offset s (by omega) (by omega) (by omega)

theorem gap_three (s : (Target h hh).Run a) (ev : h%2 = 0)
    (hx : Occurs a x) (lo : 2*(h : ℤ)+1 ≤ x) (hi : x ≤ 3*h)
    (parity : (x-h)%2 = 1) : Move a x 3 :=
  three_move s hx (odd_offset s (by omega) (by omega) (by omega))
    (first_block s (by omega) (by omega)) (nonpos s (by omega))

theorem first_three (s : (Target h hh).Run a) (ev : h%2 = 0) :
    Move a (2*(h : ℤ)+1) 3 := by
  apply gap_three s ev _ (by omega) (by omega) (by omega)
  exact odd_offset s (by omega) (by omega) (by omega)

theorem twin (s : (Target h hh).Run a) (ev : h%2 = 0)
    (hx : Occurs a x) (lo : 2*(h : ℤ)+1 ≤ x) (hi : x ≤ 3*h)
    (parity : (x-h)%2 = 1) : Move a (x+3) 1 := by
  apply one_move s (gap_three s ev hx lo hi parity).finish
  by_cases small : x+3-h ≤ 2*h+1
  · exact even_offset s (by omega) small (by omega)
  exact (first_three s ev).omit s.inc (by omega) (by omega)

theorem pairs (s : (Target h hh).Run a) (ev : h%2 = 0) (b : 4*j ≤ h+2) :
    Occurs a (2*(h : ℤ)+1+4*j) := by
  induction j with
  | zero => exact odd_offset s (by omega) (by omega) (by omega)
  | succ j ih =>
    have step := twin s ev (ih (by omega)) (by omega) (by omega) (by omega)
    rw [show 2*(h : ℤ)+1+4*↑(j+1) = 2*(h : ℤ)+1+4*j+3+1 by omega]
    exact step.finish

theorem pair_point (s : (Target h hh).Run a) (ev : h%2 = 0)
    (lo : 2*(h : ℤ)+1 ≤ x) (hi : x ≤ 3*h+3) (res : (x-2*h)%4 = 1) : Occurs a x := by
  have w := pairs s ev (j := ((x-2*h-1)/4).toNat) (by omega)
  rwa [show 2*(h : ℤ)+1+4*↑((x-2*h-1)/4).toNat = x by omega] at w

theorem even_unit (s : (Target h hh).Run a) (ev : h%2 = 0) :
    Move a (2*(h : ℤ)+4) 1 := by
  exact twin s ev (first_three s ev).start (by omega) (by omega) (by omega)

theorem two_unit (s : (Target h hh).Run a) (two : h%4 = 2) :
    Move a (3*(h : ℤ)+3) 1 := by
  have ev : h%2 = 0 := by omega
  apply one_move s (pair_point s ev (by omega) (by omega) (by omega))
  exact (first_three s ev).omit s.inc (by omega) (by omega)

end Greedy.Coincidence

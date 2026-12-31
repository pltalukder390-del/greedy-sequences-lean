module

public import FollowUp.MirrorLaw
public import FollowUp.MixedOut

/-!
# Two early holes in a backward sum-one sequence
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- The target rule. Its first few omissions determine the other two rules. -/
abbrev Target (h : ℕ) (hh : 0 < h) := back (h : ℤ) (by omega)

variable {h i : ℕ} {hh : 0 < h} {a : ℕ → ℤ} {z : ℤ}

theorem back_start (s : (Target h hh).Run a) : a 0 = 1 := by
  simpa using s.init 0 (show 0 < 1 by decide)

theorem back_legal (s : (Target h hh).Run a) (lo : a i < z)
    (miss : ∀ j, a i-(h : ℤ)*(z-a i) ≠ a j) : a (i+1) ≤ z := by
  apply s.least i z
  · simpa [Target,back] using lo
  refine ⟨?_,?_,fun j _ => ?_⟩
  · intro j hj
    rw [back_value]
    have := mul_pos (show 0 < (h : ℤ) by omega)
      (sub_pos.mpr (s.inc (show j < j+1 by omega)))
    have := s.inc hj
    omega
  · rw [back_trial]
    have := mul_pos (show 0 < (h : ℤ) by omega) (sub_pos.mpr lo)
    omega
  · rw [back_trial]
    exact miss j

theorem initial (s : (Target h hh).Run a) (hi : i ≤ h) :
    a i = (i : ℤ)+1 := by
  induction i with
  | zero => simpa using back_start s
  | succ i ih =>
    have e := ih (by omega)
    have low := s.growth (i+1)
    have upper : a (i+1) ≤ a i+1 := by
      apply back_legal s (by omega)
      intro j
      rw [show a i+1-a i = 1 by omega,mul_one]
      have := s.pos j
      omega
    omega

theorem first_jump (s : (Target h hh).Run a) : a (h+1) = (h : ℤ)+3 := by
  have e := initial s (le_refl h)
  have lo := s.inc (show h < h+1 by omega)
  have hi : a (h+1) ≤ a h+2 := by
    apply back_legal s (by omega)
    intro j
    rw [show a h+2-a h = 2 by omega]
    have := s.pos j
    omega
  have ne := s.avoids h 0
  rw [back_value,back_start s] at ne
  by_contra! bad
  rw [show a (h+1)-a h = 1 by omega,mul_one] at ne
  omega

theorem second_hole (s : (Target h hh).Run a) (two : 2 ≤ h) :
    (h : ℤ)+4 < a (h+2) := by
  have e := first_jump s
  have lo := s.inc (show h+1 < h+2 by omega)
  have ne := s.avoids (h+1) 2
  rw [back_value,initial s two,show h+1+1=h+2 by omega] at ne
  by_contra! bad
  rw [show a (h+2)-a (h+1) = 1 by omega,mul_one] at ne
  omega

theorem second_jump (s : (Target h hh).Run a) (three : 3 ≤ h) :
    a (h+2) = (h : ℤ)+5 := by
  have e := first_jump s
  have lo := second_hole s (by omega)
  have hi : a (h+2) ≤ a (h+1)+2 := by
    apply back_legal s (by omega)
    intro j
    rw [show a (h+1)+2-a (h+1) = 2 by omega]
    have := s.pos j
    omega
  omega

end Greedy.Coincidence

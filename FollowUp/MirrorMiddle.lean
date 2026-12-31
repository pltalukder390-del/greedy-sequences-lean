module

public import FollowUp.MirrorJumps

/-!
# Rejection witnesses between rows q+3 and 2q
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

variable {q i : ℤ}

theorem good_d1 (hq : 10 ≤ q) (hi : i = q+3) : Good q i (q) (2) := by
  refine sound (jump_d1 hq hi) (by omega) ((2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  have : k = 1 := by omega
  subst k
  apply rightHit (jump_a0 (i := i-q-1) hq (by omega))
  unfold loc
  ring

theorem good_d2 (hq : 10 ≤ q) (hi : i = q+3) : Good q i (2*q+3+q%2) (q-2-q%2) := by
  refine sound (jump_d2 hq hi) (by omega) ((q-2-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .d (by omega) (by omega)

theorem good_d3 (hq : 10 ≤ q) (hi : i = q+3) : Good q i (3*q+1) (q+4+q%2) := by
  refine sound (jump_d3 hq hi) (by omega) ((q+4+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k = 1
  · subst k
    apply rightHit (jump_c1 (i := i-1) hq (by omega))
    unfold loc
    ring
  by_cases he : k ≤ q+2+q%2
  · apply unitHit 0 <;> exact .d (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

theorem good_e1 (hq : 10 ≤ q) (hi : i = q+4) : Good q i (q) (2) := by
  refine sound (jump_e1 hq hi) (by omega) ((2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  have : k = 1 := by omega
  subst k
  apply rightHit (jump_a0 (i := i-q-1) hq (by omega))
  unfold loc
  ring

theorem good_e2 (hq : 10 ≤ q) (hi : i = q+4) : Good q i (2*q+4+q%2) (q-2-q%2) := by
  refine sound (jump_e2 hq hi) (by omega) ((q-2-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q-4-q%2
  · apply unitHit 0 <;> exact .e (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  by_cases h : i-k/2 ≤ q
  · exact .a (by omega) (by omega)
  · exact .b (by omega) (by omega)

theorem good_e3 (hq : 10 ≤ q) (hi : i = q+4) : Good q i (3*q+2) (q+4+q%2) := by
  refine sound (jump_e3 hq hi) (by omega) ((q+4+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q+2+q%2
  · apply unitHit 0 <;> exact .e (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

theorem good_f1 (hq : 10 ≤ q) (hi : q+5 ≤ i ∧ i ≤ 2*q) : Good q i (q) (2) := by
  refine sound (jump_f1 hq hi) (by omega) ((2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  have : k = 1 := by omega
  subst k
  apply rightHit (jump_a0 (i := i-q-1) hq (by omega))
  unfold loc
  ring

theorem good_f2 (hq : 10 ≤ q) (hi : q+5 ≤ i ∧ i ≤ 2*q) : Good q i (2*q+5+q%2) (q-4-q%2) := by
  refine sound (jump_f2 hq hi) (by omega) ((q-4-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .f (by omega) (by omega)

theorem good_f3 (hq : 10 ≤ q) (hi : q+5 ≤ i ∧ i ≤ 2*q) : Good q i (3*q+2) (q+4+q%2) := by
  refine sound (jump_f3 hq hi) (by omega) ((q+4+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .f (by omega) (by omega)

end Greedy.Mirror

module

public import FollowUp.MirrorJumps

/-!
# Complete rejection witnesses up to row q+2
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

variable {q i : ℤ}

theorem good_a0 (hq : 10 ≤ q) (hi : 0 ≤ i ∧ i < q) : Good q i (2*q+1) (2*q+1) := by
  refine sound (jump_a0 hq hi) (by omega) ((2*q+1)/2) 1 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 1 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .a (by omega) (by omega)

theorem good_a1 (hq : 10 ≤ q) (hi : i = q) : Good q i (2*q+1) (2*q+2) := by
  refine sound (jump_a1 hq hi) (by omega) ((2*q+2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ 2*q
  · apply unitHit 0 <;> exact .a (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

theorem good_b1 (hq : 10 ≤ q) (hi : i = q+1) : Good q i (q) (3) := by
  refine sound (jump_b1 hq hi) (by omega) ((3)/2) 1 (by omega) ?_ ?_ ?_
  · apply outside hq (-1) (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k = 1
  · subst k
    apply rightHit (jump_a0 (i := i-q-1) hq (by omega))
    unfold loc
    ring
  apply leftHit (k/2) 0 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

theorem good_b2 (hq : 10 ≤ q) (hi : i = q+1) : Good q i (2*q+2) (q-q%2) := by
  refine sound (jump_b2 hq hi) (by omega) ((q-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q-2
  · apply unitHit 0 <;> exact .b (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

theorem good_b3 (hq : 10 ≤ q) (hi : i = q+1) : Good q i (3*q+3) (q+q%2) := by
  refine sound (jump_b3 hq hi) (by omega) ((q+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q-1
  · apply unitHit 0 <;> exact .b (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

theorem good_c1 (hq : 10 ≤ q) (hi : i = q+2) : Good q i (q) (3) := by
  refine sound (jump_c1 hq hi) (by omega) ((3)/2) 1 (by omega) ?_ ?_ ?_
  · apply outside hq (-1) (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k = 1
  · subst k
    apply rightHit (jump_a0 (i := i-q-1) hq (by omega))
    unfold loc
    ring
  apply unitHit (-1) <;> exact .b (by omega) (by omega)

theorem good_c2 (hq : 10 ≤ q) (hi : i = q+2) : Good q i (2*q+2+q%2) (2*q+2) := by
  refine sound (jump_c2 hq hi) (by omega) ((2*q+2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q-2-q%2
  · apply unitHit 0 <;> exact .c (by omega) (by omega)
  by_cases he : k = q-q%2
  · subst k
    apply rightHit (jump_b1 (i := i-1) hq (by omega))
    unfold loc
    ring
  by_cases he : q+2-q%2 ≤ k ∧ k ≤ 2*q
  · apply unitHit 0 <;> exact .c (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .a (by omega) (by omega)

end Greedy.Mirror

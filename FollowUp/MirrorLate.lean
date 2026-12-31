module

public import FollowUp.MirrorJumps

/-!
# The last two transitional rows and the infinite tail
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

variable {q i : ℤ}

theorem good_g1 (hq : 10 ≤ q) (hi : i = 2*q+1) : Good q i (q) (2) := by
  refine sound (jump_g1 hq hi) (by omega) ((2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  have : k = 1 := by omega
  subst k
  apply rightHit (jump_f1 (i := i-1) hq (by omega))
  unfold loc
  ring

theorem good_g2 (hq : 10 ≤ q) (hi : i = 2*q+1) : Good q i (2*q+5+q%2) (q-4-q%2) := by
  refine sound (jump_g2 hq hi) (by omega) ((q-4-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .g (by omega) (by omega)

theorem good_g3 (hq : 10 ≤ q) (hi : i = 2*q+1) : Good q i (3*q+1) (q+6+q%2) := by
  refine sound (jump_g3 hq hi) (by omega) ((q+6+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k = 1
  · subst k
    apply rightHit (jump_a1 (i := i-q-1) hq (by omega))
    unfold loc
    ring
  by_cases he : k ≤ q+4+q%2
  · apply unitHit 0 <;> exact .g (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  by_cases h : i-k/2 ≤ q+4
  · exact .e (by omega) (by omega)
  · exact .f (by omega) (by omega)

theorem good_h1 (hq : 10 ≤ q) (hi : i = 2*q+2) : Good q i (q) (2) := by
  refine sound (jump_h1 hq hi) (by omega) ((2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  have : k = 1 := by omega
  subst k
  apply rightHit (jump_g1 (i := i-1) hq (by omega))
  unfold loc
  ring

theorem good_h2 (hq : 10 ≤ q) (hi : i = 2*q+2) : Good q i (2*q+6+q%2) (q-4-q%2) := by
  refine sound (jump_h2 hq hi) (by omega) ((q-4-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q-6-q%2
  · apply unitHit 0 <;> exact .h (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .f (by omega) (by omega)

theorem good_h3 (hq : 10 ≤ q) (hi : i = 2*q+2) : Good q i (3*q+2) (q+6+q%2) := by
  refine sound (jump_h3 hq hi) (by omega) ((q+6+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  by_cases he : k ≤ q+4+q%2
  · apply unitHit 0 <;> exact .h (by omega) (by omega)
  apply leftHit (k/2) 1 (by omega)
  apply Row.mem
  exact .f (by omega) (by omega)

theorem good_k1 (hq : 10 ≤ q) (hi : 2*q+3 ≤ i) : Good q i (q) (2) := by
  refine sound (jump_k1 hq hi) (by omega) ((2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  have : k = 1 := by omega
  subst k
  by_cases he : i = 2*q+3
  · apply rightHit (jump_h1 (i := i-1) hq (by omega))
    unfold loc
    ring
  apply rightHit (jump_k1 (i := i-1) hq (by omega))
  unfold loc
  ring

theorem good_k2 (hq : 10 ≤ q) (hi : 2*q+3 ≤ i) : Good q i (2*q+7+q%2) (q-6-q%2) := by
  refine sound (jump_k2 hq hi) (by omega) ((q-6-q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .k (by omega) (by omega)

theorem good_k3 (hq : 10 ≤ q) (hi : 2*q+3 ≤ i) : Good q i (3*q+2) (q+6+q%2) := by
  refine sound (jump_k3 hq hi) (by omega) ((q+6+q%2)/2) 0 (by omega) ?_ ?_ ?_
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  · apply outside hq 0 (by omega)
    intro r; cases r <;> omega
  intro k k₁ k₂
  apply unitHit 0 <;> exact .k (by omega) (by omega)

end Greedy.Mirror

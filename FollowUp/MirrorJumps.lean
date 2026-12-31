module

public import FollowUp.MirrorCoords

/-!
# The long edges between accepted intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

variable {q i : ℤ}

theorem jump_a0 (hq : 10 ≤ q) (hi : 0 ≤ i ∧ i < q) : Jump q i (2*q+1) (2*q+1) := by
  refine jump hq (.a (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .a (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_a1 (hq : 10 ≤ q) (hi : i = q) : Jump q i (2*q+1) (2*q+2) := by
  refine jump hq (.a (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .b (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_b1 (hq : 10 ≤ q) (hi : i = q+1) : Jump q i (q) (3) := by
  refine jump hq (.b (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.b (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_b2 (hq : 10 ≤ q) (hi : i = q+1) : Jump q i (2*q+2) (q-q%2) := by
  refine jump hq (.b (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.b (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_b3 (hq : 10 ≤ q) (hi : i = q+1) : Jump q i (3*q+3) (q+q%2) := by
  refine jump hq (.b (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .c (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_c1 (hq : 10 ≤ q) (hi : i = q+2) : Jump q i (q) (3) := by
  refine jump hq (.c (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.c (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_c2 (hq : 10 ≤ q) (hi : i = q+2) : Jump q i (2*q+2+q%2) (2*q+2) := by
  refine jump hq (.c (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .d (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_d1 (hq : 10 ≤ q) (hi : i = q+3) : Jump q i (q) (2) := by
  refine jump hq (.d (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.d (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_d2 (hq : 10 ≤ q) (hi : i = q+3) : Jump q i (2*q+3+q%2) (q-2-q%2) := by
  refine jump hq (.d (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.d (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_d3 (hq : 10 ≤ q) (hi : i = q+3) : Jump q i (3*q+1) (q+4+q%2) := by
  refine jump hq (.d (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .e (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_e1 (hq : 10 ≤ q) (hi : i = q+4) : Jump q i (q) (2) := by
  refine jump hq (.e (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.e (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_e2 (hq : 10 ≤ q) (hi : i = q+4) : Jump q i (2*q+4+q%2) (q-2-q%2) := by
  refine jump hq (.e (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.e (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_e3 (hq : 10 ≤ q) (hi : i = q+4) : Jump q i (3*q+2) (q+4+q%2) := by
  refine jump hq (.e (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .f (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_f1 (hq : 10 ≤ q) (hi : q+5 ≤ i ∧ i ≤ 2*q) : Jump q i (q) (2) := by
  refine jump hq (.f (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.f (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_f2 (hq : 10 ≤ q) (hi : q+5 ≤ i ∧ i ≤ 2*q) : Jump q i (2*q+5+q%2) (q-4-q%2) := by
  refine jump hq (.f (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.f (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_f3 (hq : 10 ≤ q) (hi : q+5 ≤ i ∧ i ≤ 2*q) : Jump q i (3*q+2) (q+4+q%2) := by
  refine jump hq (.f (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · by_cases e : i < 2*q
    · apply across 1; exact .f (by omega) (by omega)
    · apply across 1; exact .g (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_g1 (hq : 10 ≤ q) (hi : i = 2*q+1) : Jump q i (q) (2) := by
  refine jump hq (.g (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.g (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_g2 (hq : 10 ≤ q) (hi : i = 2*q+1) : Jump q i (2*q+5+q%2) (q-4-q%2) := by
  refine jump hq (.g (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.g (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_g3 (hq : 10 ≤ q) (hi : i = 2*q+1) : Jump q i (3*q+1) (q+6+q%2) := by
  refine jump hq (.g (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .h (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_h1 (hq : 10 ≤ q) (hi : i = 2*q+2) : Jump q i (q) (2) := by
  refine jump hq (.h (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.h (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_h2 (hq : 10 ≤ q) (hi : i = 2*q+2) : Jump q i (2*q+6+q%2) (q-4-q%2) := by
  refine jump hq (.h (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.h (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_h3 (hq : 10 ≤ q) (hi : i = 2*q+2) : Jump q i (3*q+2) (q+6+q%2) := by
  refine jump hq (.h (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .k (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_k1 (hq : 10 ≤ q) (hi : 2*q+3 ≤ i) : Jump q i (q) (2) := by
  refine jump hq (.k (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.k (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_k2 (hq : 10 ≤ q) (hi : 2*q+3 ≤ i) : Jump q i (2*q+7+q%2) (q-6-q%2) := by
  refine jump hq (.k (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · exact Row.mem (.k (by omega) (by omega))
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

theorem jump_k3 (hq : 10 ≤ q) (hi : 2*q+3 ≤ i) : Jump q i (3*q+2) (q+6+q%2) := by
  refine jump hq (.k (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · apply across 1; exact .k (by omega) (by omega)
  · intro u h₁ h₂ r; cases r <;> omega
  · intro u h₁ h₂ r; cases r <;> omega

end Greedy.Mirror

module

public import FollowUp.MirrorCoords

/-!
# All consecutive points within a block pass both rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- Left ends of accepted unit edges. -/
inductive Inside (q i t : ℤ) : Prop where
  | a (hi : 0 ≤ i ∧ i ≤ q) (ht : 1 ≤ t ∧ t < 2*q+1)
  | b (hi : i = q+1) (ht : (2 ≤ t ∧ t < q) ∨ (q+3 ≤ t ∧ t < 2*q+2) ∨
      (3*q+2-q%2 ≤ t ∧ t < 3*q+3))
  | c (hi : i = q+2) (ht : (2+q%2 ≤ t ∧ t < q) ∨ (q+3 ≤ t ∧ t < 2*q+2+q%2))
  | d (hi : i = q+3) (ht : (3+q%2 ≤ t ∧ t < q) ∨ (q+2 ≤ t ∧ t < 2*q+3+q%2))
  | e (hi : i = q+4) (ht : (4+q%2 ≤ t ∧ t < q) ∨ (q+2 ≤ t ∧ t < 2*q+4+q%2))
  | f (hi : q+5 ≤ i ∧ i ≤ 2*q) (ht : (5+q%2 ≤ t ∧ t < q) ∨
      (q+2 ≤ t ∧ t < 2*q+5+q%2) ∨ t = 3*q+1)
  | g (hi : i = 2*q+1) (ht : (5+q%2 ≤ t ∧ t < q) ∨ (q+2 ≤ t ∧ t < 2*q+5+q%2))
  | h (hi : i = 2*q+2) (ht : (6+q%2 ≤ t ∧ t < q) ∨ (q+2 ≤ t ∧ t < 2*q+6+q%2))
  | k (hi : 2*q+3 ≤ i) (ht : (7+q%2 ≤ t ∧ t < q) ∨
      (q+2 ≤ t ∧ t < 2*q+7+q%2) ∨ t = 3*q+1)

variable {q i t j u : ℤ}

theorem Inside.pair (a : Inside q i t) : Jump q i t 1 := by
  apply unitJump <;> cases a
  · exact .a (by omega) (by omega)
  · exact .b (by omega) (by omega)
  · exact .c (by omega) (by omega)
  · exact .d (by omega) (by omega)
  · exact .e (by omega) (by omega)
  · exact .f (by omega) (by omega)
  · exact .g (by omega) (by omega)
  · exact .h (by omega) (by omega)
  · exact .k (by omega) (by omega)
  · exact .a (by omega) (by omega)
  · exact .b (by omega) (by omega)
  · exact .c (by omega) (by omega)
  · exact .d (by omega) (by omega)
  · exact .e (by omega) (by omega)
  · exact .f (by omega) (by omega)
  · exact .g (by omega) (by omega)
  · exact .h (by omega) (by omega)
  · exact .k (by omega) (by omega)

set_option maxHeartbeats 3000000 in
theorem Inside.disjoint (hq : 10 ≤ q) (a : Inside q i t) (b : Row q j u)
    (shift : (u = t+2*q+1 ∧ i-1 ≤ j ∧ j ≤ i) ∨ (u = t-2*q ∧ i ≤ j ∧ j ≤ i+1)) :
    False := by
  cases a <;> cases b <;> omega

theorem Inside.good (hq : 10 ≤ q) (a : Inside q i t) : Good q i t 1 := by
  have ht : 1 ≤ t ∧ t ≤ 3*q+2 := by cases a <;> omega
  refine sound a.pair (by omega) 0 1 (by omega) ?_ ?_ (by intros; omega)
  · by_cases h : t < 2*q
    · apply outside hq (-1) (by omega)
      exact fun b => Inside.disjoint hq a b (by omega)
    · apply outside hq 0 (by omega)
      exact fun b => Inside.disjoint hq a b (by omega)
  · by_cases h : t < 2*q
    · apply outside hq 0 (by omega)
      exact fun b => Inside.disjoint hq a b (by omega)
    · apply outside hq 1 (by omega)
      exact fun b => Inside.disjoint hq a b (by omega)

end Greedy.Mirror

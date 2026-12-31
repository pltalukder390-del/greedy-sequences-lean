module

public import FollowUp.PhaseFloor

/-!
# The exceptional low heights and their outgoing gaps
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem odd_entry (o : i%2=1) :
    height L a (entry L a i)=height L a (J L a i)+3 ∧
    a (entry L a i+1)=a (entry L a i)+2 := by
  have w := (odd_word r o).2.2
  have f := from_trace (n:=1) w (by decide)
  have z := height_word (n:=0) r w (by decide)
  have d := recurrence r i
  rw [o,show coeff oddWord 1 0=20 by decide,Nat.add_zero] at z
  rw [o,shift] at d
  push_cast at z d
  exact ⟨by linarith only [z,d],f⟩

theorem low_list (lo : 2≤j) :
    j=J L a 1 ∨ j=J L a 0 ∨ j=entry L a 1 ∨ 10*(L:ℤ)-3≤height L a j := by
  by_cases small : j<12
  · exact Or.inr (Or.inr (Or.inr (seed r lo small)))
  obtain ⟨i,l,u⟩ := block r (by omega : 12≤j)
  have m := block_minimum r l u
  rcases (show i=0 ∨ i=1 ∨ 2≤i by omega) with p|p|p
  · subst i
    by_cases ne : j=J L a 0
    · exact Or.inr (Or.inl ne)
    right; right; right
    have e := (low_children r).1
    by_cases a0 : entry L a 0≤j
    · have := strict_minimum r ne a0 u
      split at this <;> omega
    have := resting_height r l (le_of_not_ge a0)
    have := minimum r (le_refl (entry L a 0)) (by unfold lastIdx span; split <;> omega)
    omega
  · subst i
    by_cases ne : j=J L a 1
    · exact Or.inl ne
    by_cases a1 : j=entry L a 1
    · exact Or.inr (Or.inr (Or.inl a1))
    right; right; right
    have e := (low_children r).2
    by_cases e1 : entry L a 1≤j
    · have z := strict_minimum r ne e1 u
      rw [ite_eq_left ⟨by decide,a1⟩] at z
      omega
    have := resting_height r l (le_of_not_ge e1)
    have := (odd_entry r (i:=1) (by decide)).1
    omega
  right; right; right
  have := floor_height r p
  have := recurrence r i
  have := shift_bound h i
  omega

theorem unique_low (lo : 2≤j) :
    height L a j=10*(L:ℤ)-9 ↔ j=J L a 1 := by
  obtain ⟨z,o⟩ := low_children r
  have e := (odd_entry r (i:=1) (by decide)).1
  constructor
  · intro v
    rcases low_list r lo with u|u|u|u <;> first | exact u | (rw [u] at v; omega) | omega
  intro v
  rwa [v]

end Greedy.Switch.Phase

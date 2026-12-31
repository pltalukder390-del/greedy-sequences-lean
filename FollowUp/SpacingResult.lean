module

public import FollowUp.SpacingTriple
public import FollowUp.SpacingCritical
public import FollowUp.SpacingAbove

/-!
# Sharpness for reciprocal sums one and thirty-one over thirty
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

theorem critical_slopes :
    critical.map Form.slope = [6,3,2] := by decide +kernel

theorem above_slopes :
    above.map Form.slope = [5,3,2] := by decide +kernel

theorem critical_sharp :
    ∃! a, Generates {F | F ∈ critical} a ∧ a 48 = 80 ∧ a 49 = 88 ∧
      ∀ i, a (i+1)-a i ≤ 8 := by
  have r := terms_valid critical_ok.positive
  obtain ⟨l,u⟩ := critical_jump r
  exact ⟨_,⟨r,l,u,gap critical_ok r⟩,fun _ s => s.1.unique r⟩

theorem above_sharp :
    ∃! a, Generates {F | F ∈ above} a ∧ a 54 = 97 ∧ a 55 = 105 ∧
      ∀ i, a (i+1)-a i ≤ 8 := by
  have r := terms_valid above_ok.positive
  obtain ⟨l,u⟩ := above_jump r
  exact ⟨_,⟨r,l,u,gap above_ok r⟩,fun _ s => s.1.unique r⟩

theorem optimal (s : ℤ) (exampleSum : s = 5 ∨ s = 6) :
    IsLeast {B : ℤ | ∀ (L : List Form), Admissible L →
      L.map Form.slope = [s,3,2] → ∀ a, Generates {F | F ∈ L} a →
        ∀ i, a (i+1)-a i ≤ B} 8 := by
  constructor
  · intro L h e a r i
    have l : L.length = 3 := by
      simpa using congrArg List.length e
    have := gap h r i
    rwa [l] at this
  intro B b
  rcases exampleSum with rfl|rfl
  · obtain ⟨a,⟨r,l,u,_⟩,_⟩ := above_sharp
    have := b _ above_ok above_slopes a r 54
    change a 55-a 54 ≤ B at this
    omega
  obtain ⟨a,⟨r,l,u,_⟩,_⟩ := critical_sharp
  have := b _ critical_ok critical_slopes a r 48
  change a 49-a 48 ≤ B at this
  omega

end Greedy.Spacing

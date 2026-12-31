module

public import FollowUp.ManyHoles

/-!
# The full inverse theorem for the period-nine enumeration
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {P : Form} {T : Set ℤ}

theorem standard_cover (w : LagTwo P) (first : 1 ∈ T) : Covered P T nonet := by
  intro z l nz
  rcases nonet_cover w z l nz with u|⟨i,e⟩
  · exact Or.inl u
  exact Or.inr ⟨1,first,i,by rwa [mark,← front_value (by decide : (0:ℤ) < 1)]⟩

theorem alternative_cover (w : Two P 1 2) (c : Clean T) (first : 1 ∈ T)
    (fill : Supplied T) : Covered P T nonet := by
  intro z l nz
  rw [nonet_spec,s9,r9] at nz
  rcases show z = 3 ∨ z = 5 ∨ (6 ≤ z ∧ z%9 = 6) ∨ (9 ≤ z ∧ z%9 = 0) ∨
      (10 ≤ z ∧ z%9 = 1) ∨ (14 ≤ z ∧ z%9 = 5) ∨ (12 ≤ z ∧ z%9 = 3)
      by omega with rfl|rfl|a|a|a|a|a
  · exact Or.inr ⟨1,first,0,by rw [mark0]; decide⟩
  · exact Or.inl ⟨0,by rw [one_two_value w]; decide⟩
  · exact Or.inr ⟨1,first,4*((z-6)/9).toNat+1,by rw [mark1]; omega⟩
  · exact Or.inr ⟨1,first,4*((z-9)/9).toNat+3,by rw [mark3]; omega⟩
  · exact Or.inr ⟨1,first,4*((z-10)/9).toNat+2,by rw [mark2]; omega⟩
  · exact Or.inr ⟨1,first,4*((z-14)/9).toNat+4,by rw [mark4]; omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, z = hole j := ⟨((z-12)/9).toNat,by unfold hole; omega⟩
  by_cases n : Need j
  · exact Or.inr ((signed_hole c j).mpr (fill j n))
  exact Or.inl ((positive_hole w j).mpr n)

/-- Signed parameters may form an infinite set. No restriction on the lag or
coefficient sum of P occurs in the assumptions. -/
theorem all_nine (p : Positive P) :
    Presents P T nonet ↔ Clean T ∧ 1 ∈ T ∧ (LagTwo P ∨ Two P 1 2 ∧ Supplied T) := by
  constructor
  · intro r
    obtain ⟨one,choice⟩ := positive_choice p r
    exact ⟨clean9 r,one,choice.imp_right fun w => ⟨w,must_supply p r w⟩⟩
  rintro ⟨c,one,w|⟨w,f⟩⟩
  · exact of_cover p c.up (by decide) nonet_inc (nonet_avoid w)
      c.safe (standard_cover w one)
  exact of_cover p c.up (by decide) nonet_inc (one_two_out w)
    c.safe (alternative_cover w c one f)

theorem no_single_signed {U : Set ℤ} (r : Presents P T nonet) (sub : U ⊆ T) :
    ¬ Generates (signedSet U) nonet :=
  five_needs_positive ((clean9 r).mono sub)

end Greedy.Many

module

public import FollowUp.TwelveRow8

/-!
# Covering every excluded integer for the eight-periodic word
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {P : Form}

theorem oct_avoid (w : LagTwo P) (i : ℕ) : ¬ Occurs oct (P.value oct i) := by
  rw [lag_value w,oct_spec,s8,r8]
  obtain ⟨k,h,e⟩ := oct_cases i
  omega

theorem oct_out (i : ℕ) : ¬ Occurs oct ((front 2 (by decide)).value oct i) := by
  rw [front_value,oct_spec,s8,r8]
  obtain ⟨k,h,e⟩ := oct_cases i
  omega

/-- The exceptional windows include the sums 17, 20, 25 and the forward
values 19, 17 that occur after the end of the observed prefix. -/
theorem oct_cover (w : LagTwo P) (z : ℤ) (l : 0 < z) (no : ¬ Occurs oct z) :
    Images P 2 (by decide) oct z := by
  rw [oct_spec,s8,r8] at no
  rcases show z = 4 ∨ z = 5 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 12 ∨ z = 19 ∨ z = 20 ∨
      (16 ≤ z ∧ z%8 = 0) ∨ (17 ≤ z ∧ z%8 = 1) ∨ (27 ≤ z ∧ z%8 = 3) ∨
      (28 ≤ z ∧ z%16 = 12) ∨ (36 ≤ z ∧ z%16 = 4) by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|a|a|a|a|a
  · exact Or.inl ⟨0,by rw [lag_value w]; decide⟩
  · exact Or.inr ⟨1,by rw [front_value]; decide⟩
  · exact Or.inl ⟨1,by rw [lag_value w]; decide⟩
  · exact Or.inr ⟨3,by rw [front_value]; decide⟩
  · exact Or.inl ⟨2,by rw [lag_value w]; decide⟩
  · exact Or.inr ⟨2,by rw [front_value]; decide⟩
  · exact Or.inr ⟨4,by rw [front_value]; decide⟩
  · exact Or.inl ⟨4,by rw [lag_value w]; decide⟩
  · exact Or.inr ⟨4*((z-16)/8).toNat+6,by
      rw [front_value,oct_after _ (by omega),oct_after _ (by omega)]; omega⟩
  · exact Or.inr ⟨4*((z-17)/8).toNat+7,by
      rw [front_value,oct_after _ (by omega),oct_after _ (by omega)]; omega⟩
  · exact Or.inr ⟨4*((z-27)/8).toNat+9,by
      rw [front_value,oct_after _ (by omega),oct_after _ (by omega)]; omega⟩
  · exact Or.inl ⟨4*((z-28)/16).toNat+6,by
      rw [lag_value w,oct_after _ (by omega),oct_after _ (by omega)]; omega⟩
  exact Or.inl ⟨4*((z-36)/16).toNat+8,by
    rw [lag_value w,oct_after _ (by omega),oct_after _ (by omega)]; omega⟩

theorem oct_pair (p : Positive P) (w : LagTwo P) :
    Several.Run P (front 2 (by decide)) oct :=
  of_coverage p _ (by decide) oct_inc (oct_avoid w) oct_out (oct_cover w)

theorem primitive8 : Primitive r8 8 := by
  intro d l u all
  have a := all 2 (by omega)
  have b := all 5 (by omega)
  have c := all 6 (by omega)
  have e := all 7 (by omega)
  unfold r8 at *
  omega

theorem oct_exact : Exact (Occurs oct) 12 8 r8 := by
  apply exact_from (by decide) primitive8
  · intro x hx
    rw [oct_spec,s8,r8]
    omega
  rw [oct_spec,s8,r8]
  omega

end Greedy.Twelve

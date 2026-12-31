module

public import FollowUp.TwelveRow9

/-!
# The positive rule fills the two interlaced progressions for period nine
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {P : Form}

theorem nonet_avoid (w : LagTwo P) (i : ℕ) : ¬ Occurs nonet (P.value nonet i) := by
  rw [lag_value w,nonet_spec,s9,r9]
  obtain ⟨k,h,e⟩ := nonet_cases i
  omega

theorem nonet_out (i : ℕ) : ¬ Occurs nonet ((front 1 (by decide)).value nonet i) := by
  rw [front_value,nonet_spec,s9,r9]
  obtain ⟨k,h,e⟩ := nonet_cases i
  omega

theorem nrow1 (j : ℕ) : nonet (4*j+1) = 9*(j:ℤ)+2 := by
  simp [nonet]
  omega

theorem nrow2 (j : ℕ) : nonet (4*j+2) = 9*(j:ℤ)+4 := by
  simp [nonet]
  omega

theorem nrow3 (j : ℕ) : nonet (4*j+3) = 9*(j:ℤ)+7 := by
  simp [nonet]
  omega

theorem nrow4 (j : ℕ) : nonet (4*j+4) = 9*(j:ℤ)+8 := by
  simp [nonet]
  omega

theorem nrow5 (j : ℕ) : nonet (4*j+5) = 9*(j:ℤ)+11 := by
  simp [nonet]
  omega

theorem nrow6 (j : ℕ) : nonet (4*j+6) = 9*(j:ℤ)+13 := by
  simp [nonet]
  omega

theorem nonet_cover (w : LagTwo P) (z : ℤ) (l : 0 < z) (no : ¬ Occurs nonet z) :
    Images P 1 (by decide) nonet z := by
  rw [nonet_spec,s9,r9] at no
  rcases show z = 3 ∨ z = 5 ∨ (6 ≤ z ∧ z%9 = 6) ∨ (9 ≤ z ∧ z%9 = 0) ∨
      (10 ≤ z ∧ z%9 = 1) ∨ (14 ≤ z ∧ z%9 = 5) ∨
      (12 ≤ z ∧ z%18 = 12) ∨ (21 ≤ z ∧ z%18 = 3) by omega with
    rfl|rfl|a|a|a|a|a|a
  · exact Or.inr ⟨0,by rw [front_value]; decide⟩
  · exact Or.inl ⟨0,by rw [lag_value w]; decide⟩
  · exact Or.inr ⟨4*((z-6)/9).toNat+1,by rw [front_value, Nat.add_assoc, nrow1, nrow2]; omega⟩
  · exact Or.inr ⟨4*((z-9)/9).toNat+3,by rw [front_value, Nat.add_assoc, nrow3, nrow4]; omega⟩
  · exact Or.inr ⟨4*((z-10)/9).toNat+2,by rw [front_value, Nat.add_assoc, nrow2, nrow3]; omega⟩
  · exact Or.inr ⟨4*((z-14)/9).toNat+4,by rw [front_value, Nat.add_assoc, nrow4, nrow5]; omega⟩
  · exact Or.inl ⟨4*((z-12)/18).toNat+2,by rw [lag_value w, Nat.add_assoc, nrow2, nrow4]; omega⟩
  exact Or.inl ⟨4*((z-21)/18).toNat+4,by rw [lag_value w, Nat.add_assoc, nrow4, nrow6]; omega⟩

theorem nonet_pair (p : Positive P) (w : LagTwo P) :
    Several.Run P (front 1 (by decide)) nonet :=
  of_coverage p _ (by decide) nonet_inc (nonet_avoid w) nonet_out (nonet_cover w)

theorem primitive9 : Primitive r9 9 := by
  intro d l u all
  have a := all 2 (by omega)
  have b := all 4 (by omega)
  have c := all 7 (by omega)
  have e := all 8 (by omega)
  unfold r9 at *
  omega

theorem nonet_exact : Exact (Occurs nonet) 2 9 r9 := by
  apply exact_from (by decide) primitive9
  · intro x hx
    rw [nonet_spec,s9,r9]
    omega
  rw [nonet_spec,s9,r9]
  omega

end Greedy.Twelve

module

public import FollowUp.ManyModel

/-!
# Exactly which signed rules avoid the period-nine set?
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {h x : ℤ} {T : Set ℤ}

def Clean (T : Set ℤ) := ∀ h ∈ T, 0 < h ∧ h%3 = 1

theorem marks9 (h : ℤ) (i : ℕ) :
    mark nonet h i = 2+h ∨ ∃ j : ℤ, 0 ≤ j ∧
      (mark nonet h i = 9*j+4+2*h ∨ mark nonet h i = 9*j+7+3*h ∨
       mark nonet h i = 9*j+8+h ∨ mark nonet h i = 9*j+11+3*h) := by
  obtain ⟨j,l,a|a|a|a|a⟩ := nonet_cases i
  · left; rw [mark,a.1,a.2.1]; ring
  · right; refine ⟨j,l,Or.inl ?_⟩; rw [mark,a.1,a.2.1]; ring
  · right; refine ⟨j,l,Or.inr (Or.inl ?_)⟩; rw [mark,a.1,a.2.1]; ring
  · right; refine ⟨j,l,Or.inr (Or.inr (Or.inl ?_))⟩; rw [mark,a.1,a.2.1]; ring
  right; refine ⟨j,l,Or.inr (Or.inr (Or.inr ?_))⟩; rw [mark,a.1,a.2.1]; ring

theorem mark1 (h : ℤ) (j : ℕ) : mark nonet h (4*j+1) = 9*(j:ℤ)+4+2*h := by
  rw [mark,Nat.add_assoc,nrow1,nrow2]; ring

theorem mark2 (h : ℤ) (j : ℕ) : mark nonet h (4*j+2) = 9*(j:ℤ)+7+3*h := by
  rw [mark,Nat.add_assoc,nrow2,nrow3]; ring

theorem mark3 (h : ℤ) (j : ℕ) : mark nonet h (4*j+3) = 9*(j:ℤ)+8+h := by
  rw [mark,Nat.add_assoc,nrow3,nrow4]; ring

theorem mark4 (h : ℤ) (j : ℕ) : mark nonet h (4*j+4) = 9*(j:ℤ)+11+3*h := by
  rw [mark,Nat.add_assoc,nrow4,nrow5]; ring

theorem mark0 (h : ℤ) : mark nonet h 0 = 2+h := by
  change 2+h*(2-1) = 2+h
  ring

theorem safe9 : Safe nonet h ↔ 0 < h ∧ h%3 = 1 := by
  constructor
  · intro s
    let j := (-h).toNat
    have a := s (4*j+2)
    have b := s (4*j+4)
    rw [mark2,nonet_spec,s9,r9] at a
    rw [mark4,nonet_spec,s9,r9] at b
    have c : h%3 = 1 := by unfold j at *; omega
    refine ⟨?_,c⟩
    by_contra! neg
    have bad := s (4*((-h-2)/3).toNat+2)
    rw [mark2,nonet_spec,s9] at bad
    omega
  rintro ⟨lo,rem⟩ i
  rw [nonet_spec,s9,r9]
  have := marks9 h i
  rcases this with a|⟨j,l,a⟩ <;> omega

theorem clean9 {P : Form} (r : Presents P T nonet) : Clean T :=
  fun _ m => safe9.mp (r.safe m)

end Greedy.Many

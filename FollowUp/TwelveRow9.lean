module

public import FollowUp.TwelveForce

/-!
# The period-nine support
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

def nonet (i : ℕ) : ℤ :=
  if i = 0 then 1
  else
    let j := (i:ℤ)-1
    2+2*j+(j+2)/4-(j+1)/4+j/4

def r9 (z : ℤ) := z = 2 ∨ z = 4 ∨ z = 7 ∨ z = 8

def s9 (z : ℤ) := z = 1 ∨ 2 ≤ z ∧ r9 (z%9)

theorem nonet_cases (i : ℕ) :
    ∃ k : ℤ, 0 ≤ k ∧
      ((nonet i = 1 ∧ nonet (i+1) = 2 ∧ nonet (i+2) = 4) ∨
       (nonet i = 9*k+2 ∧ nonet (i+1) = 9*k+4 ∧ nonet (i+2) = 9*k+7) ∨
       (nonet i = 9*k+4 ∧ nonet (i+1) = 9*k+7 ∧ nonet (i+2) = 9*k+8) ∨
       (nonet i = 9*k+7 ∧ nonet (i+1) = 9*k+8 ∧ nonet (i+2) = 9*k+11) ∨
       (nonet i = 9*k+8 ∧ nonet (i+1) = 9*k+11 ∧ nonet (i+2) = 9*k+13)) := by
  by_cases e : i = 0
  · subst i; exact ⟨0,by decide,by decide⟩
  refine ⟨((i:ℤ)-1)/4,by omega,Or.inr ?_⟩
  simp [nonet,e]
  by_cases a : i%4 = 1
  · exact Or.inl (by omega)
  by_cases b : i%4 = 2
  · exact Or.inr (Or.inl (by omega))
  by_cases c : i%4 = 3
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  exact Or.inr (Or.inr (Or.inr (by omega)))

theorem nonet_inc : StrictMono nonet := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨k,h,e⟩ := nonet_cases i
  omega

theorem nonet_spec (z : ℤ) : Occurs nonet z ↔ s9 z := by
  unfold s9 r9
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,h,e⟩ := nonet_cases i
    omega
  rintro (rfl|⟨l,h|h|h|h⟩)
  · exact ⟨0,by decide⟩
  · exact ⟨4*(z/9).toNat+1,by simp [nonet]; omega⟩
  · exact ⟨4*(z/9).toNat+2,by simp [nonet]; omega⟩
  · exact ⟨4*(z/9).toNat+3,by simp [nonet]; omega⟩
  exact ⟨4*(z/9).toNat+4,by simp [nonet]; omega⟩

end Greedy.Twelve

module

public import FollowUp.TwelveForce

/-!
# Enumerating the eight-periodic tail with its six exceptional terms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

def oct (i : ℕ) : ℤ :=
  if h : i < 6 then ([1,2,3,6,7,11] : List ℤ)[i]'h
  else
    let j := (i : ℤ)-6
    13+j+2*((j+1)/4)+2*(j/4)

def r8 (z : ℤ) := z = 2 ∨ z = 5 ∨ z = 6 ∨ z = 7

def s8 (z : ℤ) := z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 6 ∨ z = 7 ∨ z = 11 ∨
  (12 ≤ z ∧ r8 (z%8))

theorem oct_cases (i : ℕ) :
    ∃ k : ℤ, 0 ≤ k ∧
      ((oct i = 1 ∧ oct (i+1) = 2 ∧ oct (i+2) = 3) ∨
       (oct i = 2 ∧ oct (i+1) = 3 ∧ oct (i+2) = 6) ∨
       (oct i = 3 ∧ oct (i+1) = 6 ∧ oct (i+2) = 7) ∨
       (oct i = 6 ∧ oct (i+1) = 7 ∧ oct (i+2) = 11) ∨
       (oct i = 7 ∧ oct (i+1) = 11 ∧ oct (i+2) = 13) ∨
       (oct i = 11 ∧ oct (i+1) = 13 ∧ oct (i+2) = 14) ∨
       (oct i = 8*k+13 ∧ oct (i+1) = 8*k+14 ∧ oct (i+2) = 8*k+15) ∨
       (oct i = 8*k+14 ∧ oct (i+1) = 8*k+15 ∧ oct (i+2) = 8*k+18) ∨
       (oct i = 8*k+15 ∧ oct (i+1) = 8*k+18 ∧ oct (i+2) = 8*k+21) ∨
       (oct i = 8*k+18 ∧ oct (i+1) = 8*k+21 ∧ oct (i+2) = 8*k+22)) := by
  by_cases e : i < 6
  · refine ⟨0,by omega,?_⟩
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨((i : ℤ)-6)/4,by omega,?_⟩
  right; right; right; right; right; right
  unfold oct
  simp only [dite_eq_right e,dite_eq_right (show ¬ i+1 < 6 by omega),
    dite_eq_right (show ¬ i+2 < 6 by omega)]
  by_cases a : i%4 = 2
  · exact Or.inl (by omega)
  by_cases b : i%4 = 3
  · exact Or.inr (Or.inl (by omega))
  by_cases c : i%4 = 0
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  exact Or.inr (Or.inr (Or.inr (by omega)))

theorem oct_inc : StrictMono oct := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨k,h,e⟩ := oct_cases i
  omega

theorem oct_after (i : ℕ) (h : 6 ≤ i) :
    oct i = 13+((i:ℤ)-6)+2*(((i:ℤ)-6+1)/4)+2*(((i:ℤ)-6)/4) := by
  simp [oct, show ¬i < 6 by omega]

theorem oct_spec (z : ℤ) : Occurs oct z ↔ s8 z := by
  unfold s8 r8
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,h,e⟩ := oct_cases i
    omega
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|⟨l,h|h|h|h⟩)
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨4,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨4*((z-18)/8).toNat+9,by rw [oct_after _ (by omega)]; omega⟩
  · exact ⟨4*((z-13)/8).toNat+6,by rw [oct_after _ (by omega)]; omega⟩
  · exact ⟨4*((z-14)/8).toNat+7,by rw [oct_after _ (by omega)]; omega⟩
  exact ⟨4*((z-15)/8).toNat+8,by rw [oct_after _ (by omega)]; omega⟩

end Greedy.Twelve

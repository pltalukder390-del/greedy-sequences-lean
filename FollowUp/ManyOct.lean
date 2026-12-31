module

public import FollowUp.ManyArity

/-!
# Rigidity of the signed rules for the eight-periodic example
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

theorem orow6 (j : ℕ) : oct (4*j+6) = 8*(j:ℤ)+13 := by
  rw [oct_after _ (by omega)]
  omega

theorem orow7 (j : ℕ) : oct (4*j+7) = 8*(j:ℤ)+14 := by
  rw [oct_after _ (by omega)]
  omega

theorem orow8 (j : ℕ) : oct (4*j+8) = 8*(j:ℤ)+15 := by
  rw [oct_after _ (by omega)]
  omega

theorem orow9 (j : ℕ) : oct (4*j+9) = 8*(j:ℤ)+18 := by
  rw [oct_after _ (by omega)]
  omega

theorem orow10 (j : ℕ) : oct (4*j+10) = 8*(j:ℤ)+21 := by
  rw [oct_after _ (by omega)]
  omega

theorem omark6 (h : ℤ) (j : ℕ) : mark oct h (4*j+6) = 8*(j:ℤ)+14+h := by
  rw [mark,Nat.add_assoc,orow6,orow7]; ring

theorem omark7 (h : ℤ) (j : ℕ) : mark oct h (4*j+7) = 8*(j:ℤ)+15+h := by
  rw [mark,Nat.add_assoc,orow7,orow8]; ring

theorem omark8 (h : ℤ) (j : ℕ) : mark oct h (4*j+8) = 8*(j:ℤ)+18+3*h := by
  rw [mark,Nat.add_assoc,orow8,orow9]; ring

theorem omark9 (h : ℤ) (j : ℕ) : mark oct h (4*j+9) = 8*(j:ℤ)+21+3*h := by
  rw [mark,Nat.add_assoc,orow9,orow10]; ring

theorem possible8 {h : ℤ} (s : Safe oct h) : h%8 = 2 ∨ h%8 = 5 := by
  let j := (-h).toNat
  have a := s (4*j+6)
  have b := s (4*j+7)
  have c := s (4*j+8)
  have d := s (4*j+9)
  rw [omark6,oct_spec,s8,r8] at a
  rw [omark7,oct_spec,s8,r8] at b
  rw [omark8,oct_spec,s8,r8] at c
  rw [omark9,oct_spec,s8,r8] at d
  have q : h%8 = 0 ∨ h%8 = 1 ∨ h%8 = 2 ∨ h%8 = 3 ∨
      h%8 = 4 ∨ h%8 = 5 ∨ h%8 = 6 ∨ h%8 = 7 := by omega
  unfold j at *
  rcases q with q|q|q|q|q|q|q|q <;> omega

theorem safe8 {h : ℤ} : Safe oct h ↔ h = 2 := by
  constructor
  · intro s
    rcases possible8 s with a|a
    · by_cases l : h < 0
      · have b := s (4*((-18-3*h)/8).toNat+9)
        rw [omark9,oct_spec,s8] at b
        omega
      have b := s 1
      rw [show mark oct h 1 = 3+h by change 3+h*(3-2) = 3+h; ring,oct_spec,s8,r8] at b
      omega
    by_cases l : h < 0
    · have b := s (4*((-3-h)/8).toNat+6)
      rw [omark6,oct_spec,s8] at b
      omega
    have b := s 0
    rw [show mark oct h 0 = 2+h by change 2+h*(2-1) = 2+h; ring,oct_spec,s8,r8] at b
    omega
  rintro rfl i
  rw [mark,← front_value (by decide : (0:ℤ) < 2)]
  exact oct_out i

end Greedy.Many

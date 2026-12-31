module

public import FollowUp.CoincidenceCover
public import FollowUp.MirrorPeriod

/-!
# The common word and its primitive period
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- Residues 1,2,3,5 in each block of seven, enumerated from index zero. -/
def seven (i : ℕ) : ℤ := (i : ℤ)+1+((i : ℤ)+1)/4+2*((i : ℤ)/4)

def kept (z : ℤ) := z%7 = 1 ∨ z%7 = 2 ∨ z%7 = 3 ∨ z%7 = 5

theorem seven_inc : StrictMono seven := by
  intro i j l
  unfold seven
  omega


theorem seven_cases (i : ℕ) :
    ∃ k : ℤ, 0 ≤ k ∧
      ((seven i = 7*k+1 ∧ seven (i+1) = 7*k+2 ∧ seven (i+2) = 7*k+3) ∨
       (seven i = 7*k+2 ∧ seven (i+1) = 7*k+3 ∧ seven (i+2) = 7*k+5) ∨
       (seven i = 7*k+3 ∧ seven (i+1) = 7*k+5 ∧ seven (i+2) = 7*k+8) ∨
       (seven i = 7*k+5 ∧ seven (i+1) = 7*k+8 ∧ seven (i+2) = 7*k+9)) := by
  refine ⟨(i : ℤ)/4,by omega,?_⟩
  unfold seven
  by_cases l : i%4 = 0
  · exact Or.inl (by omega)
  by_cases m : i%4 = 1
  · exact Or.inr (Or.inl (by omega))
  by_cases r : i%4 = 2
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  exact Or.inr (Or.inr (Or.inr (by omega)))

theorem seven_spec (z : ℤ) : Occurs seven z ↔ 0 < z ∧ kept z := by
  unfold kept
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,h,e⟩ := seven_cases i
    omega
  rintro ⟨lo,h|h|h|h⟩
  · exact ⟨4*(z/7).toNat,by unfold seven; omega⟩
  · exact ⟨4*(z/7).toNat+1,by unfold seven; omega⟩
  · exact ⟨4*(z/7).toNat+2,by unfold seven; omega⟩
  exact ⟨4*(z/7).toNat+3,by unfold seven; omega⟩

theorem seven_back : (Target 2 (by decide)).Run seven := by
  apply of_backward _ (by decide) seven_inc
  · intro i
    rw [seven_spec,kept]
    obtain ⟨k,h,e⟩ := seven_cases i
    omega
  intro i z lo hi
  rw [seven_spec,kept]
  obtain ⟨k,h,e⟩ := seven_cases i
  omega

theorem seven_out (i : ℕ) : ¬ Occurs seven ((front 4 (by decide)).value seven i) := by
  rw [front_value,seven_spec,kept]
  obtain ⟨k,h,e⟩ := seven_cases i
  omega

theorem seven_pos {F : Form} (p : Partners F) (i : ℕ) : ¬ Occurs seven (F.value seven i) := by
  obtain ⟨k,h,t⟩ := seven_cases i
  rcases pair_output p seven i with ⟨_,e⟩|⟨_,e⟩ <;>
    rw [e,seven_spec,kept] <;> omega

theorem cover_four {F : Form} (p : Partners F) (z : ℤ) (lo : 0 < z) (hz : z%7 = 4) :
    ∃ i, F.value seven i = z := by
  rcases p with ⟨d,f,l⟩|⟨d,f,o,l⟩
  · let j := (z/21).toNat
    have w (i : ℕ) : F.value seven i = 2*seven i + seven (i+1) := by
      simp [Form.value,Form.trial,d,f,l]
    rcases (show z%21 = 4 ∨ z%21 = 11 ∨ z%21 = 18 by omega) with h|h|h
    · exact ⟨4*j,by rw [w]; unfold seven j; omega⟩
    · exact ⟨4*j+2,by rw [w]; unfold seven j; omega⟩
    exact ⟨4*j+3,by rw [w]; unfold seven j; omega⟩
  let j := (z/14).toNat
  have w (i : ℕ) : F.value seven i = seven i + seven (i+2) := by
    simp [Form.value,Form.trial,d,f,o,l,sum_range_succ]
  by_cases h : z%14 = 4
  · exact ⟨4*j,by rw [w]; unfold seven j; omega⟩
  exact ⟨4*j+2,by rw [w]; unfold seven j; omega⟩

theorem seven_pair {F : Form} (p : Positive F) (ok : Partners F) :
    Several.Run F (front 4 (by decide)) seven := by
  apply of_coverage p _ (by decide) seven_inc (seven_pos ok) seven_out
  intro z lo nz
  rw [seven_spec,kept] at nz
  by_cases h : z%7 = 4
  · exact Or.inl (cover_four ok z lo h)
  right
  by_cases k : z%7 = 6
  · exact ⟨4*(z/7).toNat,by rw [front_value]; unfold seven; omega⟩
  exact ⟨4*((z-7)/7).toNat+1,by rw [front_value]; unfold seven; omega⟩

theorem primitive_seven : Primitive kept 7 := by
  intro d l r all
  have a := all 1 (by omega)
  have b := all 2 (by omega)
  have c := all 3 (by omega)
  have e := all 5 (by omega)
  unfold kept at *
  omega

end Greedy.Coincidence

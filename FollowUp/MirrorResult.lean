module

public import FollowUp.MirrorCases
public import FollowUp.MirrorFour
public import FollowUp.MirrorLarge

/-!
# Classification of all even parameters in the reversed pair
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

def firstResidue (q : ℤ) := if q ≤ 9 then q-1 else 7+q%2

def onset (q : ℤ) : ℤ :=
  if q = 3 then 107 else if q = 4 then 174 else if q = 5 then 257 else
  if q = 6 then 356 else if q = 7 then 516 else if q = 8 then 653 else
  if q = 9 then 806 else 8*q^2+13*q+4

variable {q : ℤ} {a : ℕ → ℤ}

theorem residue_bounds (hq : 3 ≤ q) : 2 ≤ firstResidue q ∧ firstResidue q ≤ q-1 := by
  unfold firstResidue
  split <;> omega

theorem even_profile (hq : 3 ≤ q) :
    Profile (2*q) (2*q+2) (onset q) (4*q+1) (tri q (firstResidue q)) := by
  by_cases large : 10 ≤ q
  · have e : onset q = 8*q^2+13*q+4 := by unfold onset; split_ifs <;> omega
    rw [e,firstResidue,ite_eq_right (by omega)]
    obtain ⟨c,r,_⟩ := large_run large
    exact ⟨_,c,r,(large_classification large r).1,largest_gap large r⟩
  have : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact profile6
  · exact profile8
  · exact profile10
  · exact profile12
  · exact profile14
  · exact profile16
  exact profile18

/-- Volume 2, Observation 8.3 and Chapter 12, Question 10, for p = 2q ≥ 6.
The case p = 4 is given in profile4, count4 and asymmetric4. -/
theorem observation83 (hq : 3 ≤ q)
    (r : Several.Run (back (2*q) (by omega)) (front (2*q) (by omega)) a) :
    Exact (Occurs a) (onset q) (4*q+1) (tri q (firstResidue q)) ∧
    Peak a (2*q+2) ∧ (triset q (firstResidue q)).card = (2*q+2).toNat ∧
    (Symmetric (4*q+1) (tri q (firstResidue q)) ↔ q ≤ 9) := by
  obtain ⟨e,g⟩ := (even_profile hq).all r
  refine ⟨e,g,tri_count (residue_bounds hq),?_⟩
  rw [tri_symmetric (residue_bounds hq),firstResidue]
  split <;> omega

theorem exception (r : Several.Run (back 4 (by decide)) (front 4 (by decide)) a) :
    Exact (Occurs a) 126 114 exceptional ∧ Peak a 10 ∧ residues4.card = 53 ∧
      ¬ Symmetric 114 exceptional := by
  obtain ⟨e,g⟩ := profile4.all r
  exact ⟨e,g,count4,asymmetric4⟩

end Greedy.Mirror

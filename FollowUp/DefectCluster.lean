module

public import FollowUp.DefectResult

/-!
# Two marks per input index, with three units between different indices
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def Cluster (a : ℕ → ℤ) (i : ℕ) (z : ℤ) : Prop :=
  z = 2*a i+a (i+1) ∨ ∃ j : ℕ, i=j+1 ∧ z=a j+2*a (i+1)

def Fast (a : ℕ → ℤ) (z : ℤ) : Prop := ∃ i, Cluster a i z

variable {a : ℕ → ℤ} {x y z : ℤ} {i j : ℕ}

theorem fast_iff : Fast a z ↔ Output first a z ∨ Output second a z := by
  constructor
  · rintro ⟨i,h|⟨j,e,h⟩⟩
    · exact Or.inl ⟨i,by rw [first,two_value,h]; norm_num⟩
    exact Or.inr ⟨j,by rw [second,three_value,h,e]; norm_num⟩
  rintro (⟨i,h⟩|⟨i,h⟩)
  · rw [first,two_value] at h
    exact ⟨i,Or.inl (by simpa using h.symm)⟩
  rw [second,three_value] at h
  exact ⟨i+1,Or.inr ⟨i,rfl,by simpa using h.symm⟩⟩

theorem clusters_apart (inc : StrictMono a) (u : Cluster a i x) (v : Cluster a j y)
    (lt : i < j) : x+3 ≤ y := by
  have l := inc lt
  have t := inc (show i+1 < j+1 by omega)
  have b := inc (show i < i+1 by omega)
  rcases u with u|⟨k,h,u⟩ <;> rcases v with v|⟨d,e,v⟩
  · omega
  · have := inc.monotone (show i ≤ d by omega); omega
  · have := inc (show k < i by omega)
    have := inc.monotone (show i+1 ≤ j by omega)
    omega
  have := inc (show k < d by omega)
  omega

theorem same_center (inc : StrictMono a) (u : Cluster a i x) (v : Cluster a j y)
    (l : x < y) (h : y < x+3) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · have := clusters_apart inc u v e; omega
  · exact e
  have := clusters_apart inc v u e
  omega

theorem fast_three (inc : StrictMono a) (u : Fast a x) (v : Fast a y) (w : Fast a z)
    (l : x < y) (r : y < z) (h : y < x+3) (g : z < y+3) : False := by
  obtain ⟨i,u⟩ := u
  obtain ⟨j,v⟩ := v
  obtain ⟨k,w⟩ := w
  have e := same_center inc u v l h
  have d := same_center inc v w r g
  subst j k
  have eq : ∀ t, Cluster a i t → t = 2*a i+a (i+1) ∨ t = a (i-1)+2*a (i+1) := by
    rintro t (h|⟨j,b,h⟩)
    · exact Or.inl h
    exact Or.inr (by rw [show i-1=j by omega,h])
  have s := eq x u
  have t := eq y v
  have a' := eq z w
  omega

end Greedy.Defect

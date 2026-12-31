module

public import FollowUp.MirrorPeriod

/-!
# Primitive three-block words and the exact criterion for reflection
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- A single parameter l describes the three final blocks. -/
def tri (q l t : ℤ) : Prop :=
  (l ≤ t ∧ t ≤ q) ∨ (q+2 ≤ t ∧ t ≤ 2*q+l) ∨ (3*q+1 ≤ t ∧ t ≤ 3*q+2)

def triset (q l : ℤ) : Finset ℤ :=
  Icc l q ∪ Icc (q+2) (2*q+l) ∪ Icc (3*q+1) (3*q+2)

def Symmetric (m : ℤ) (T : ℤ → Prop) :=
  ∀ t, 0 ≤ t → t < m → (T t ↔ T ((-t)%m))

variable {q l t : ℤ}

theorem mem_tri : t ∈ triset q l ↔ tri q l t := by
  simp only [triset,mem_union,mem_Icc,tri,or_assoc]

theorem tri_count (hl : 2 ≤ l ∧ l ≤ q-1) : (triset q l).card = (2*q+2).toNat := by
  have ab : Disjoint (Icc l q) (Icc (q+2) (2*q+l)) := by
    simp only [disjoint_left,mem_Icc]
    omega
  have bc : Disjoint (Icc l q ∪ Icc (q+2) (2*q+l)) (Icc (3*q+1) (3*q+2)) := by
    simp only [disjoint_left,mem_union,mem_Icc]
    omega
  simp only [triset,card_union_of_disjoint bc,card_union_of_disjoint ab,Int.card_Icc]
  omega

/-- Only the end of the last block precedes a gap of at least q. -/
theorem short_next (hl : 2 ≤ l ∧ l ≤ q-1) (ht : tri q l t) (lt : t < 3*q+2) :
    ∃ z, t < z ∧ z ≤ 3*q+2 ∧ z ≤ t+q-1 ∧ tri q l z := by
  unfold tri at *
  by_cases a : t = q
  · exact ⟨q+2,by omega⟩
  by_cases b : t = 2*q+l
  · exact ⟨3*q+1,by omega⟩
  exact ⟨t+1,by omega⟩

theorem tri_primitive (hl : 2 ≤ l ∧ l ≤ q-1) : Primitive (tri q l) (4*q+1) := by
  intro d hd hm same
  have h := same (3*q+2) (by omega)
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ 3*q+2) (by omega)] at h
  have hy := h.mp (by unfold tri; omega)
  by_cases small : 3*q+2+d < 4*q+1
  · rw [Int.emod_eq_of_lt (by omega) small] at hy
    unfold tri at hy
    omega
  rw [wrap (by omega) (by omega)] at hy
  obtain ⟨z,lo,hi,dist,hz⟩ := short_next hl hy (by omega)
  have e := same (4*q+1+z-d) (by omega)
  rw [sub_add_cancel,Int.add_emod_left,
    Int.emod_eq_of_lt (by omega : 0 ≤ z) (by omega)] at e
  have he := e.mpr hz
  by_cases lt : 4*q+1+z-d < 4*q+1
  · rw [Int.emod_eq_of_lt (by omega) lt] at he
    unfold tri at he
    omega
  rw [wrap (by omega) (by omega)] at he
  unfold tri at he
  omega

theorem neg_residue {m : ℤ} (ht : 0 < t) (hm : t < m) : (-t)%m = m-t := by
  rw [← Int.add_emod_left m (-t),Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem tri_symmetric (hl : 2 ≤ l ∧ l ≤ q-1) :
    Symmetric (4*q+1) (tri q l) ↔ l = q-1 := by
  constructor
  · intro h
    have e := h (q+2) (by omega) (by omega)
    rw [neg_residue (by omega) (by omega)] at e
    unfold tri at e
    omega
  intro he t lo hi
  by_cases hz : t = 0
  · simp [hz]
  rw [neg_residue (by omega) hi]
  unfold tri
  omega

end Greedy.Mirror

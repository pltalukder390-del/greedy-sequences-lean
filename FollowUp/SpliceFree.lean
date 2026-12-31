module

public import FollowUp.SplicePrefix

/-!
# Admissibility and insertion of a largest element
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

variable {A : Finset ℕ} {b i j : ℕ}

theorem clip_free (free : ConsecutiveSumFree A) (i j : ℕ) :
    ConsecutiveSumFree (Icc i j ∩ A) := by
  intro m n k hit
  have e : Icc m n ∩ (Icc i j ∩ A) = Icc (max i m) (min j n) ∩ A := by
    ext x
    simp only [mem_inter,mem_Icc]
    by_cases h : x ∈ A <;> simp [h]
    tauto
  rw [e] at k hit
  exact free _ _ k (mem_inter.mp hit).2

theorem free_drop (ht : Below A b) (free : ConsecutiveSumFree (insert b A)) :
    ConsecutiveSumFree A := by
  by_cases pb : 0 < b
  · have e : Icc 0 (b-1) ∩ insert b A = A := by
      ext x
      rw [mem_inter,mem_Icc,mem_insert]
      constructor
      · rintro ⟨_,rfl|hx⟩
        · omega
        · exact hx
      · intro hx
        have := ht x hx
        exact ⟨⟨by omega, by omega⟩,Or.inr hx⟩
    exact e ▸ clip_free free 0 (b-1)
  · have e : A = ∅ := eq_empty_of_forall_notMem (fun x hx => pb ((Nat.zero_le x).trans_lt (ht x hx)))
    simp [e,ConsecutiveSumFree]

theorem free_no_hit (ht : Below A b) (pb : 0 < b)
    (free : ConsecutiveSumFree (insert b A)) : ¬Hit A b := by
  rintro ⟨u,v,⟨i,rfl⟩,⟨j,rfl⟩,he⟩
  have ij : i ≤ j := le_of_not_ge (fun h => by have := pre_mono A h; omega)
  have sm : total (Ico i j ∩ A) = b := by have := pre_gap A ij;omega
  have large : 2 ≤ (Ico i j ∩ A).card := by
    by_contra h
    rcases (show (Ico i j ∩ A).card = 0 ∨ (Ico i j ∩ A).card = 1 by omega) with e|e
    · rw [card_eq_zero.mp e] at sm
      simp [total] at sm
      omega
    · obtain ⟨x,hx⟩ := card_eq_one.mp e
      have mx : x ∈ Ico i j ∩ A := hx.symm ▸ mem_singleton_self _
      have := ht x (mem_inter.mp mx).2
      simp [hx,total] at sm
      omega
  have e : Icc i (min b j - 1) ∩ insert b A = Ico i j ∩ A := by
    have pj : 0 < j := by
      by_contra h
      have := pre_mono A (by omega : j ≤ i)
      omega
    ext x
    simp only [mem_inter,mem_insert,mem_Icc,mem_Ico]
    by_cases h : x ∈ A
    · have := ht x h
      simp only [h, or_true,and_true]
      omega
    · simp [h]
      omega
  apply free i (min b j - 1)
  · rw [e]
    exact large
  · rw [e]
    change total _ ∈ insert b A
    rw [sm]
    exact mem_insert_self _ _

theorem free_insert (ht : Below A b) (pb : 0 < b) (pos : Positive A)
    (free : ConsecutiveSumFree A) (miss : ¬Hit A b) : ConsecutiveSumFree (insert b A) := by
  intro i j len hit
  let W := Icc i j ∩ insert b A
  change total W ∈ insert b A at hit
  by_cases hb : b ∈ W
  · have hpos : Positive W := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).2 with rfl|hx
      · exact pb
      · exact pos x hx
    have gt := total_gt hpos len hb
    rcases mem_insert.mp hit with h|h
    · omega
    · have := ht _ h
      omega
  have e : W = Icc i j ∩ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,h⟩ := mem_inter.mp hx
      rcases mem_insert.mp h with rfl|h
      · contradiction
      · exact mem_inter.mpr ⟨a,h⟩
    · intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_insert_of_mem (mem_inter.mp hx).2⟩
  change 2 ≤ W.card at len
  rw [e] at len hit
  rcases mem_insert.mp hit with sm|h
  · have ij : i ≤ j := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Icc i j ∩ A).card by omega)
      obtain ⟨l,r⟩ := mem_Icc.mp (mem_inter.mp hx).1
      exact l.trans r
    apply miss
    refine ⟨_,_,⟨i,rfl⟩,⟨j+1,rfl⟩,?_⟩
    exact (interval_sum A ij).symm.trans (congrArg (pre A i + ·) sm)
  · exact free _ _ len h

end Greedy.Splice

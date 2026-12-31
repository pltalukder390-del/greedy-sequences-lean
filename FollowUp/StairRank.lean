module

public import FollowUp.StairModel

/-!
# Counting ranks without assuming a particular seed
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a z : ℕ → ℕ} {c i j x : ℕ}

theorem Partition.exclusive (p : Partition c a z) (m : Hit a x) (n : Hit z x) :
    x ≤ c := by
  by_contra! h
  exact (p.full x h).mp m n

theorem Partition.high (p : Partition c a z) (l : x ≤ a i) (r : x ≤ z j) :
    x ≤ i+j+c+1 := by
  classical
  have cover : range x ⊆ (range i).image a ∪ (range j).image z ∪ range (c+1) := by
    intro y e
    have u := mem_range.mp e
    by_cases small : y ≤ c
    · exact mem_union_right _ (mem_range.mpr (by omega))
    apply mem_union_left
    by_cases m : Hit z y
    · obtain ⟨k,g⟩ := m
      exact mem_union_right _ (mem_image.mpr
        ⟨k,mem_range.mpr (p.rise.lt_iff_lt.mp (by omega)),g⟩)
    obtain ⟨k,g⟩ := (p.full y (by omega)).mpr m
    exact mem_union_left _ (mem_image.mpr
      ⟨k,mem_range.mpr (p.inc.lt_iff_lt.mp (by omega)),g⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have e := card_union_le ((range i).image a) ((range j).image z)
  rw [card_range,card_range] at h
  rw [card_image_of_injective _ p.inc.injective,card_image_of_injective _ p.rise.injective,
    card_range,card_range] at e
  omega

theorem Partition.low (p : Partition c a z) (l : a i ≤ x) (r : z j ≤ x) :
    i+j ≤ x+c+1 := by
  have u : (range i).image a ∪ (range j).image z ⊆ range x := by
    intro y e
    rw [mem_range]
    rcases mem_union.mp e with m|m
    · obtain ⟨k,g,rfl⟩ := mem_image.mp m
      exact (p.inc (mem_range.mp g)).trans_le l
    obtain ⟨k,g,rfl⟩ := mem_image.mp m
    exact (p.rise (mem_range.mp g)).trans_le r
  have v : (range i).image a ∩ (range j).image z ⊆ range (c+1) := by
    intro y e
    obtain ⟨m,n⟩ := mem_inter.mp e
    obtain ⟨k,_,b⟩ := mem_image.mp m
    obtain ⟨q,_,d⟩ := mem_image.mp n
    exact mem_range.mpr (Nat.lt_succ_of_le (p.exclusive ⟨k,b⟩ ⟨q,d⟩))
  have h := add_le_add (card_le_card u) (card_le_card v)
  rw [card_union_add_card_inter,card_image_of_injective _ p.inc.injective,
    card_image_of_injective _ p.rise.injective,card_range,card_range,card_range,card_range] at h
  omega

theorem before (inc : StrictMono a) (l : a 0 < x) :
    ∃ i, a i < x ∧ x ≤ a (i+1) := by
  have help (k : ℕ) (u : x ≤ a k) : ∃ i, a i < x ∧ x ≤ a (i+1) := by
    induction k with
    | zero => omega
    | succ i ih =>
      rcases lt_or_ge (a i) x with e|e
      · exact ⟨i,e,u⟩
      exact ih e
  exact help x (start_le inc x)

end Greedy.Stair

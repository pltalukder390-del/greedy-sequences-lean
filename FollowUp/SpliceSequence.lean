module

public import FollowUp.SpliceUnion
public import Mathlib.Data.Nat.Nth

/-!
# From points on an interval to the indexed condition in Erdős problem 839
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

def SumOfConsecutiveFree (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ j k : ℕ, j ≤ k → k < i → a i ≠ ∑ l ∈ Icc j k, a l

structure ListValid (a : ℕ → ℕ) : Prop where
  pos : ∀ i, 1 ≤ a i
  inc : StrictMono a
  free : SumOfConsecutiveFree a

variable {a : ℕ → ℕ} {D : Set ℕ} {i j k m n N : ℕ}

theorem indexed_block (inc : StrictMono a) (pos : ∀ i, 1 ≤ a i) (cap : a k ≤ N) (j : ℕ) :
    Icc (a j) (a k) ∩ segment (Set.range a) N = (Icc j k).image a := by
  ext x
  rw [mem_inter, mem_Icc, mem_segment, mem_image]
  constructor
  · rintro ⟨⟨l,r⟩,_,u,rfl⟩
    exact ⟨u,mem_Icc.mpr ⟨inc.le_iff_le.mp l,inc.le_iff_le.mp r⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨l,r⟩ := mem_Icc.mp hu
    exact ⟨⟨inc.monotone l,inc.monotone r⟩,⟨pos _, (inc.monotone r).trans cap⟩,u,rfl⟩

theorem indexed_free (h : Admissible (Set.range a)) (inc : StrictMono a) :
    ListValid a := by
  have p : ∀ i, 1 ≤ a i := fun i => h.1 _ ⟨i,rfl⟩
  refine ⟨p,inc,?_⟩
  intro i j k jk ki eq
  rcases jk.eq_or_lt with same|lt
  · subst k
    simp at eq
    exact (inc ki).ne eq.symm
  have b := indexed_block inc p (inc ki).le j
  have many : 2 ≤ (Icc (a j) (a k) ∩ segment (Set.range a) (a i)).card := by
    rw [b,card_image_of_injective _ inc.injective,Nat.card_Icc]
    omega
  apply h.2 (a i) _ _ many
  rw [b,sum_image inc.injective.injOn]
  change (∑ l ∈ Icc j k, a l) ∈ segment _ _
  rw [← eq]
  exact mem_segment.mpr ⟨⟨p i,le_rfl⟩,i,rfl⟩

theorem enumerate (h : Admissible D) (inf : D.Infinite) :
    ∃ a, ListValid a ∧ Set.range a = D := by
  let a := Nat.nth (fun x => x ∈ D)
  have e : Set.range a = D := Nat.range_nth_of_infinite inf
  have inc : StrictMono a := Nat.nth_strictMono inf
  exact ⟨a,indexed_free (by rw [e];exact h) inc,e⟩

theorem ListValid.asSet (v : ListValid a) : Admissible (Set.range a) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨l,rfl⟩
    exact v.pos l
  intro N m n many hit
  let W := Icc m n ∩ segment (Set.range a) N
  change total W ∈ segment (Set.range a) N at hit
  have ne : W.Nonempty := card_pos.mp (show 0 < W.card from lt_of_lt_of_le (by decide) many)
  obtain ⟨_,⟨_,j,hj⟩⟩ := mem_inter.mp (W.min'_mem ne) |>.imp_right mem_segment.mp
  obtain ⟨_,⟨_,k,hk⟩⟩ := mem_inter.mp (W.max'_mem ne) |>.imp_right mem_segment.mp
  have first : a j ∈ W := hj.symm ▸ W.min'_mem ne
  have last : a k ∈ W := hk.symm ▸ W.max'_mem ne
  have cap := (mem_segment.mp (mem_inter.mp last).2).1.2
  have eq : W = (Icc j k).image a := by
    rw [← indexed_block v.inc v.pos cap]
    ext x
    constructor
    · intro hx
      refine mem_inter.mpr ⟨mem_Icc.mpr ?_,(mem_inter.mp hx).2⟩
      rw [hj,hk]
      exact ⟨W.min'_le x hx,W.le_max' x hx⟩
    · intro hx
      obtain ⟨l,r⟩ := mem_Icc.mp (mem_inter.mp hx).1
      have lo := (mem_Icc.mp (mem_inter.mp first).1).1
      have hi := (mem_Icc.mp (mem_inter.mp last).1).2
      exact mem_inter.mpr ⟨mem_Icc.mpr ⟨lo.trans l,r.trans hi⟩,(mem_inter.mp hx).2⟩
  obtain ⟨i,hi⟩ := (mem_segment.mp hit).2
  have lt := total_gt (fun _ hx => (mem_segment.mp (mem_inter.mp hx).2).1.1) many last
  have jk : j ≤ k := v.inc.le_iff_le.mp (by rw [hj];exact W.min'_le _ last)
  have ki : k < i := v.inc.lt_iff_lt.mp (by rw [hi];exact lt)
  apply v.free i j k jk ki
  rw [hi,eq,total,sum_image v.inc.injective.injOn]

end Greedy.Splice

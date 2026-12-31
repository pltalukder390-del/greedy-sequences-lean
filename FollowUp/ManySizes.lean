module

public import FollowUp.ManyMinimal
public import Mathlib.Data.Set.Card

/-!
# Counting the minimal parameter sets
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

/-- The strictly increasing enumeration of 0,1,3,4,6,7,... -/
def nth (i : ℕ) := i+i/2

def listed (i : ℕ) := point (nth i)

def shortList (t : ℕ) : Set ℤ := listed '' (↑(range (t-t/3)) : Set ℕ)

theorem listed_inj : Function.Injective listed := by
  intro i j e
  unfold listed point nth at e
  omega

theorem short_iff (h : ℤ) (t : ℕ) :
    h ∈ shortList t ↔ ∃ j, j < t ∧ Need j ∧ h = point j := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    have lt := mem_range.mp (Finset.mem_coe.mp hi)
    refine ⟨nth i,?_,?_,rfl⟩
    · unfold nth; omega
    unfold Need nth; omega
  rintro ⟨j,l,n,rfl⟩
  unfold Need at n
  refine ⟨j-j/3,Finset.mem_coe.mpr (mem_range.mpr (by omega)),?_⟩
  unfold listed
  rw [show nth (j-j/3) = j by unfold nth; omega]

theorem cut_set (t : ℕ) :
    cut t = insert 1 (insert (ray t) (shortList t)) := by
  ext h
  rw [Set.mem_insert_iff,Set.mem_insert_iff,short_iff]
  rfl

theorem short_fin (t : ℕ) : (shortList t).Finite :=
  Set.Finite.image listed (Finset.finite_toSet _)

theorem cut_fin (t : ℕ) : (cut t).Finite := by
  rw [cut_set]
  exact ((short_fin t).insert _).insert _

theorem cut_size (t : ℕ) : (cut t).ncard = t-t/3+2 := by
  have a : 1 ∉ insert (ray t) (shortList t) := by
    rw [Set.mem_insert_iff,short_iff]
    rintro (e|⟨j,_,_,e⟩)
    · unfold ray at e; omega
    unfold point at e; omega
  have b : ray t ∉ shortList t := by
    rw [short_iff]
    rintro ⟨j,_,_,e⟩
    unfold point ray at e; omega
  rw [cut_set,Set.ncard_insert_of_notMem a ((short_fin t).insert _),
    Set.ncard_insert_of_notMem b (short_fin t),shortList,Set.ncard_image_of_injective _ listed_inj,
    Set.ncard_coe_finset,card_range]

theorem points_infinite : points.Infinite := by
  refine Set.Infinite.mono (s := Set.range listed) ?_ (Set.infinite_range_of_injective listed_inj)
  rintro h ⟨i,rfl⟩
  exact Or.inr ⟨nth i,by unfold Need nth; omega,rfl⟩

end Greedy.Many

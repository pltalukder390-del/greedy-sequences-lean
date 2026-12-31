module

public import FollowUp.BandPool
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greedy repair and permanent witnesses

We consider sums of successive terms of the final ordered set. The
interval formulation agrees definitionally with the predicate used in
the Formal Conjectures file for Erdős problem 867. An omission is witnessed
by a consecutive block that survives all subsequent decisions.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Icc m n ∩ A).card → (∑ a ∈ Icc m n ∩ A, a) ∉ A

structure Block (A W : Finset ℕ) : Prop where
  sub : W ⊆ A
  convex : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ A, x ≤ z → z ≤ y → z ∈ W

def total (W : Finset ℕ) : ℕ := ∑ x ∈ W, x

def Witness (A : Finset ℕ) (z : ℕ) : Prop :=
  ∃ W, Block A W ∧ 2 ≤ W.card ∧ total W = z

structure Repair (C A : Finset ℕ) : Prop where
  sub : A ⊆ C
  good : ∀ z ∈ A, ¬ Witness A z
  lost : ∀ z ∈ C, z ∉ A → Witness A z

theorem Repair.free {C A : Finset ℕ} (h : Repair C A) : ConsecutiveSumFree A := by
  intro m n k hs
  apply h.good _ hs
  refine ⟨Icc m n ∩ A,⟨inter_subset_right,?_⟩,k,rfl⟩
  intro x hx y hy z hz l r
  have left := (mem_Icc.mp (mem_inter.mp hx).1).1
  have right := (mem_Icc.mp (mem_inter.mp hy).1).2
  exact mem_inter.mpr ⟨mem_Icc.mpr ⟨left.trans l,r.trans right⟩,hz⟩

theorem Block.insert_top {A W : Finset ℕ} {t : ℕ} (h : Block A W)
    (ht : ∀ z ∈ A, z < t) : Block (insert t A) W := by
  refine ⟨fun _ hz => mem_insert_of_mem (h.sub hz),?_⟩
  intro x hx y hy z hz l r
  rcases mem_insert.mp hz with rfl|hz
  · have := ht y (h.sub hy)
    omega
  exact h.convex x hx y hy z hz l r

theorem Block.drop_top {A W : Finset ℕ} {t : ℕ} (h : Block (insert t A) W)
    (ht : t ∉ W) : Block A W := by
  refine ⟨?_,fun x hx y hy z hz => h.convex x hx y hy z (mem_insert_of_mem hz)⟩
  intro z hz
  rcases mem_insert.mp (h.sub hz) with rfl|ha
  · contradiction
  exact ha

theorem total_gt {W : Finset ℕ} {z : ℕ} (hp : ∀ x ∈ W, 0 < x)
    (hk : 2 ≤ W.card) (hz : z ∈ W) : z < total W := by
  have pos : (W.erase z).Nonempty := by
    rw [← card_pos,card_erase_of_mem hz]
    omega
  have p : 0 < ∑ x ∈ W.erase z, x :=
    sum_pos (fun x hx => hp x (mem_erase.mp hx).2) pos
  unfold total
  rw [← add_sum_erase W (fun x => x) hz]
  omega

theorem repair_exists (C : Finset ℕ) (hp : ∀ x ∈ C, 0 < x) : ∃ A, Repair C A := by
  induction C using Finset.induction_on_max with
  | empty =>
    exact ⟨∅,Subset.rfl,by simp,by simp⟩
  | insert t C ht ih =>
    obtain ⟨A,r⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    have top : ∀ z ∈ A, z < t := fun z hz => ht z (r.sub hz)
    by_cases forbid : Witness A t
    · refine ⟨A,⟨fun _ hz => mem_insert_of_mem (r.sub hz),r.good,?_⟩⟩
      intro z hz ne
      rcases mem_insert.mp hz with rfl|hz
      · exact forbid
      exact r.lost z hz ne
    refine ⟨insert t A,⟨insert_subset_insert t r.sub,?_,?_⟩⟩
    · rintro z hz ⟨W,hW,k,sm⟩
      by_cases new : t ∈ W
      · have pw : ∀ x ∈ W, 0 < x := fun x hx =>
          hp x (insert_subset_insert t r.sub (hW.sub hx))
        have high := total_gt pw k new
        rcases mem_insert.mp hz with rfl|hz
        · omega
        have := top z hz
        omega
      have old : Witness A z := ⟨W,hW.drop_top new,k,sm⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact forbid old
      exact r.good z hz old
    intro z hz ne
    rw [mem_insert,not_or] at ne
    have hc := (mem_insert.mp hz).resolve_left ne.1
    obtain ⟨W,hW,k,sm⟩ := r.lost z hc ne.2
    exact ⟨W,hW.insert_top top,k,sm⟩

end Greedy.Bands

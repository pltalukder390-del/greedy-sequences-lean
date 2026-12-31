module

public import FollowUp.SpliceCeiling

/-!
# An admissible suffix with a large discarded initial sum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

variable {A : Finset ℕ} {n d j N : ℕ} {w : ℝ}

theorem part_inc (A : Finset ℕ) (h : d ≤ n) : part A d ≤ part A n :=
  recSum_mono (inter_subset_inter (Icc_subset_Icc le_rfl h) (Subset.refl _))

theorem part_step (A : Finset ℕ) (d : ℕ) : part A (d+1) ≤ part A d + 1 := by
  have sub : Icc 1 (d+1) ∩ A ⊆ Icc 1 d ∩ A ∪ {d+1} := by
    intro a ha
    rw [mem_union,mem_singleton,mem_inter,mem_Icc]
    obtain ⟨l,r⟩ := mem_inter.mp ha
    have := mem_Icc.mp l
    exact or_iff_not_imp_right.mpr fun ne => ⟨by omega,r⟩
  apply le_trans ((recSum_mono sub).trans (recSum_union _ _))
  apply add_le_add_right
  simp only [recSum,sum_singleton,Nat.cast_add,Nat.cast_one]
  exact (div_le_one (by positivity)).mpr (by simp)

theorem choose_head (A : Finset ℕ) (n : ℕ) (p : 0 < w) (h : w ≤ part A n) :
    ∃ d ≤ n, w ≤ part A d ∧ part A d ≤ w+1 := by
  induction n with
  | zero =>
    simp [part,recSum] at h
    exact False.elim (p.not_ge h)
  | succ n ih =>
    rcases le_or_gt w (part A n) with le|lt
    · obtain ⟨d,l,a,b⟩ := ih le
      exact ⟨d,Nat.le.step l,a,b⟩
    exact ⟨n+1,le_rfl,h,(part_step A n).trans (by linarith only [lt])⟩

def slice (A : Finset ℕ) (d n : ℕ) := Icc (d+1) n ∩ A

theorem part_split (A : Finset ℕ) (h : d ≤ n) :
    part A d + recSum (slice A d n) = part A n := by
  have dis : Disjoint (Icc 1 d ∩ A) (slice A d n) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_Icc.mp (mem_inter.mp hx).1).2
    have := (mem_Icc.mp (mem_inter.mp hy).1).1
    omega
  have e : Icc 1 d ∩ A ∪ slice A d n = Icc 1 n ∩ A := by
    ext x
    simp only [slice,mem_union,mem_inter,mem_Icc]
    by_cases a : x ∈ A <;> simp [a]
    omega
  unfold part recSum
  rw [← sum_union dis,e]

theorem slice_bound (A : Finset ℕ) (d n j : ℕ) (h : d ≤ j) :
    part A d + part (slice A d n) j ≤ part A j := by
  have sub : Icc 1 j ∩ slice A d n ⊆ slice A d j := by
    intro x hx
    obtain ⟨i,q⟩ := mem_inter.mp hx
    obtain ⟨hl,m⟩ := mem_inter.mp q
    exact mem_inter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hl).1,(mem_Icc.mp i).2⟩,m⟩
  exact (add_le_add_right (recSum_mono sub) _).trans (part_split A h).le

theorem best_part (N j : ℕ) : part (best N) j ≤ peak j :=
  recSum_le_peak inter_subset_left (clip_free (best_spec N).2 _ _)

theorem best_quarter (N : ℕ) : peak N ≤ part (best N) (N/4) + 4 := by
  have sub : best N ⊆ Icc 1 (N/4) ∩ best N ∪ Icc (N/4+1) N := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Icc.mp ((best_spec N).1 hx)
    rw [mem_union,mem_inter,mem_Icc,mem_Icc]
    rcases le_or_gt x (N/4) with h|h
    · exact Or.inl ⟨⟨l,h⟩,hx⟩
    · exact Or.inr ⟨h,r⟩
  exact ((recSum_mono sub).trans (recSum_union _ _)).trans (add_le_add_right (recSum_tail _) _)

theorem select_suffix {z : ℝ} (p : 0 ≤ z) (h : 0 < peak N - 3*z - 5) :
    ∃ d ≤ N/4, peak N-3*z-5 ≤ part (best N) d ∧
      3*z ≤ recSum (slice (best N) d (N/4)) := by
  have a := best_quarter N
  obtain ⟨d,l,u,v⟩ := choose_head (best N) (N/4) h (by linarith only [a,p])
  exact ⟨d,l,u,by linarith only [part_split (best N) l,v,a]⟩

end Greedy.Splice

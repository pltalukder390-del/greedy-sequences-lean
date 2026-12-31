module

public import FollowUp.BandGreedy

/-!
# Prefix sums and differences of consecutive blocks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

def before (A : Finset ℕ) (i : ℕ) := A.filter (· < i)

def pre (A : Finset ℕ) (i : ℕ) := total (before A i)

def Cut (A : Finset ℕ) (u : ℕ) := ∃ i, pre A i = u

def Hit (A : Finset ℕ) (z : ℕ) := ∃ u v, Cut A u ∧ Cut A v ∧ v = u+z

def Below (A : Finset ℕ) (b : ℕ) := ∀ a ∈ A, a < b

def Positive (A : Finset ℕ) := ∀ a ∈ A, 0 < a

variable {A : Finset ℕ} {a b i j u v z : ℕ}

theorem mem_before : a ∈ before A i ↔ a ∈ A ∧ a < i := mem_filter

theorem cut_zero (A : Finset ℕ) : Cut A 0 := ⟨0,by simp [pre,before,total]⟩

theorem pre_total (ht : Below A i) : pre A i = total A := by
  unfold pre before
  rw [filter_eq_self.mpr ht]

theorem pre_mono (A : Finset ℕ) (h : i ≤ j) : pre A i ≤ pre A j := by
  apply sum_le_sum_of_subset
  intro a ha
  exact mem_before.mpr ⟨(mem_before.mp ha).1,(mem_before.mp ha).2.trans_le h⟩

theorem pre_le (A : Finset ℕ) (i : ℕ) : pre A i ≤ total A :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem Cut.le (h : Cut A u) : u ≤ total A := by
  obtain ⟨i,rfl⟩ := h
  exact pre_le A i

theorem member_le_total (h : a ∈ A) : a ≤ total A :=
  single_le_sum (f:=fun x => x) (fun _ _ => Nat.zero_le _) h

theorem pre_gap (A : Finset ℕ) (h : i ≤ j) :
    pre A i + total (Ico i j ∩ A) = pre A j := by
  have e : before A i ∪ (Ico i j ∩ A) = before A j := by
    ext x
    simp only [mem_union, mem_before, mem_inter, mem_Ico]
    by_cases hx : x ∈ A <;> simp [hx]
    omega
  have d : Disjoint (before A i) (Ico i j ∩ A) := by
    apply disjoint_left.mpr
    intro x hu hv
    exact (mem_before.mp hu).2.not_ge (mem_Ico.mp (mem_inter.mp hv).1).1
  unfold pre total
  rw [← sum_union d,e]

theorem interval_sum (A : Finset ℕ) (h : i ≤ j) :
    pre A i + total (Icc i j ∩ A) = pre A (j+1) := by
  have g := pre_gap A (Nat.le.step h)
  rw [show Ico i j.succ = Icc i j by ext; simp [Nat.lt_succ_iff]] at g
  exact g

theorem gap_member (h : pre A i < pre A j) :
    ∃ a ∈ A, i ≤ a ∧ a < j ∧ pre A i + a ≤ pre A j := by
  have le : i ≤ j := le_of_not_ge (fun e => h.not_ge (pre_mono A e))
  have gap := pre_gap A le
  have ne : (Ico i j ∩ A).Nonempty := by
    by_contra! bad
    rw [bad] at gap
    simp [total] at gap
    omega
  obtain ⟨a,ha⟩ := ne
  have rng := mem_Ico.mp (mem_inter.mp ha).1
  have m := member_le_total ha
  exact ⟨a,(mem_inter.mp ha).2,rng.1,rng.2,by omega⟩

theorem Cut.spacing (lo : Cut A u) (hi : Cut A v) (hu : 0 < u) (uv : u < v)
    (pos : Positive A) : u + 2 ≤ v := by
  obtain ⟨i,rfl⟩ := lo
  obtain ⟨j,rfl⟩ := hi
  obtain ⟨a,_,l,_,h⟩ := gap_member uv
  have ne : (before A i).Nonempty := by
    by_contra! bad
    simp [pre,bad,total] at hu
  obtain ⟨b,hb⟩ := ne
  obtain ⟨hb,bi⟩ := mem_before.mp hb
  have pb := pos b hb
  omega

theorem Cut.total_mem (A : Finset ℕ) : Cut A (total A) :=
  ⟨total A+1, pre_total fun _ h => Nat.lt_succ_of_le (member_le_total h)⟩

theorem Below.new (ht : Below A b) : b ∉ A := fun e => (ht b e).false

theorem total_insert (ht : Below A b) : total (insert b A) = b + total A :=
  sum_insert ht.new

theorem Cut.keep (ht : Below A b) (hu : Cut A u) : Cut (insert b A) u := by
  obtain ⟨i,rfl⟩ := hu
  refine ⟨min i b,?_⟩
  have h : before (insert b A) (min i b) = before A i := by
    ext a
    rw [mem_before,mem_insert,mem_before]
    constructor
    · rintro ⟨rfl|ha, lt⟩
      · omega
      · exact ⟨ha,by omega⟩
    · rintro ⟨ha,lt⟩
      exact ⟨Or.inr ha,lt_min lt (ht a ha)⟩
  unfold pre
  rw [h]

theorem Cut.split (ht : Below A b) (hu : Cut (insert b A) u) :
    Cut A u ∨ u = total (insert b A) := by
  obtain ⟨i,rfl⟩ := hu
  by_cases h : b < i
  · right
    apply pre_total
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact h
    · exact (ht a ha).trans h
  left
  refine ⟨i,?_⟩
  unfold pre before
  simp [filter_insert,h]

end Greedy.Splice

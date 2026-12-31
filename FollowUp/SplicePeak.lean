module

public import FollowUp.SpliceStage
public import FollowUp.RateMaximum

/-!
# The finite reciprocal maximum and losses from truncating a list
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Rates Filter
noncomputable section

variable {A B P : Finset ℕ} {N M : ℕ}

theorem recSum_mono (h : A ⊆ B) : recSum A ≤ recSum B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem recSum_union (A B : Finset ℕ) :
    recSum (A ∪ B) ≤ recSum A + recSum B := by
  have e : A ∪ B = A ∪ (B \ A) := by ext; simp
  rw [e]
  apply le_trans _ (add_le_add_right (recSum_mono (show B \ A ⊆ B from sdiff_subset)) (recSum A))
  unfold recSum
  rw [sum_union (by exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)]

theorem candidates_nonempty (N : ℕ) : (candidates N).Nonempty :=
  ⟨∅,mem_candidates.mpr ⟨empty_subset _,by simp [ConsecutiveSumFree]⟩⟩

def best (N : ℕ) :=
  (exists_max_image (candidates N) recSum (candidates_nonempty N)).choose

def peak (N : ℕ) := recSum (best N)

theorem best_spec (N : ℕ) :
    best N ⊆ Icc 1 N ∧ ConsecutiveSumFree (best N) :=
  mem_candidates.mp
    (exists_max_image (candidates N) recSum (candidates_nonempty N)).choose_spec.1

theorem recSum_le_peak (sub : A ⊆ Icc 1 N) (h : ConsecutiveSumFree A) :
    recSum A ≤ peak N :=
  (exists_max_image (candidates N) recSum (candidates_nonempty N)).choose_spec.2 _
    (mem_candidates.mpr ⟨sub,h⟩)

theorem peak_mono : Monotone peak := by
  intro N M le
  obtain ⟨s,h⟩ := best_spec N
  apply recSum_le_peak _ h
  exact s.trans (Icc_subset_Icc le_rfl le)

theorem peak_nonneg (N : ℕ) : 0 ≤ peak N := recSum_nonneg _

theorem recSum_head (s : ℕ) : recSum (Icc 1 s) ≤ (s:ℝ) := by
  calc
    _ ≤ ∑ _x ∈ Icc 1 s, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      have h : (1:ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
      exact (div_le_iff₀ (by linarith : (0:ℝ) < x)).mpr (by simpa using h)
    _ = _ := by simp

theorem recSum_tail (N : ℕ) : recSum (Icc (N/4+1) N) ≤ 4 := by
  let d := N/4+1
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d];omega)
  have cap : ((Icc d N).card:ℝ) ≤ 4*d := by
    exact_mod_cast (show (Icc d N).card ≤ 4*d by rw [Nat.card_Icc];dsimp [d];omega)
  calc
    _ ≤ ∑ _x ∈ Icc d N, (1:ℝ)/d := by
      apply sum_le_sum
      intro x hx
      exact div_le_div_of_nonneg_left (by norm_num) dp (by exact_mod_cast (mem_Icc.mp hx).1)
    _ = ((Icc d N).card:ℝ)/d := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := (div_le_iff₀ dp).mpr cap

def middle (s N : ℕ) : Finset ℕ := Icc (s+2) (N/4) ∩ best N

theorem middle_bound (s N : ℕ) :
    peak N ≤ recSum (middle s N) + ((s:ℝ)+5) := by
  have sub : best N ⊆ middle s N ∪ (Icc 1 (s+1) ∪ Icc (N/4+1) N) := by
    intro x hx
    obtain ⟨l,u⟩ := mem_Icc.mp ((best_spec N).1 hx)
    simp only [middle,mem_union,mem_inter,mem_Icc,hx,and_true]
    omega
  apply (recSum_mono sub).trans
  apply (recSum_union _ _).trans
  apply add_le_add_right
  apply (recSum_union _ _).trans
  have h := add_le_add (recSum_head (s+1)) (recSum_tail N)
  push_cast at h
  linarith only [h]

end

end Greedy.Splice

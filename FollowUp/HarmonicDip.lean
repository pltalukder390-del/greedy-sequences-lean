module

public import FollowUp.HarmonicFinite

/-!
# A low prefix in every sufficiently long multiplicative interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section

theorem avg_reverse {X N : ℕ} (px : 0 < X) (le : X ≤ N) :
    Real.log (N:ℝ) - Real.log X ≤ avg X N (fun n => n) + 1 := by
  calc
    _ ≤ avg X N (fun n => (n:ℝ) + 1) := by
      rw [← sum_Ico_sub (fun n : ℕ => Real.log n) le]
      apply sum_le_sum
      intro n hn
      have p : 0 < (n:ℝ) := by exact_mod_cast px.trans_le (mem_Ico.mp hn).1
      have q := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at q
      push_cast
      refine q.trans (le_of_eq ?_)
      unfold weight
      field_simp
    _ ≤ _ := by
      rw [avg_add]
      exact add_le_add_right (const_cap px le (by norm_num : (0:ℝ) ≤ 1)) _

def count (a : Stream) (n : ℕ) := (indices a n).card

theorem count_eq (a : Stream) (n : ℕ) :
    accum (indicator a) n = count a n := by
  have zero (z : ℕ) (h : ¬a.has z) : hit a z = 0 := by simp [hit,h]
  have one (i : ℕ) : hit a (a i) = 1 := by
    simp [hit,show a.has (a i) from ⟨i,rfl⟩]
  rw [indicator_sum,index_sum a n _ zero]
  simp [one,count]

theorem count_le (a : Stream) (n : ℕ) : (count a n:ℝ) ≤ n := by
  rw [← count_eq]
  calc
    _ ≤ ∑ _i ∈ Ioc 0 n, (1:ℝ) := sum_le_sum fun i _ => (indicator_range a i).2
    _ = (n:ℝ) := by simp [Nat.card_Ioc]

theorem lower_mass {X N : ℕ} (px : 0 < X) (le : X ≤ N)
    {a : Stream} {r : ℝ} (pr : 0 ≤ r)
    (above : ∀ n ∈ Ico X N, r*n ≤ count a n) :
    r * (Real.log (N:ℝ) - Real.log X - 1) ≤ mass a X N + 1 := by
  have h₁ : r * (Real.log (N:ℝ) - Real.log X - 1) ≤ avg X N (accum (indicator a)) := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (avg_reverse px le)) pr)
    rw [← avg_mul]
    apply avg_mono px
    intro n hn
    rw [count_eq]
    exact above n hn
  rw [mass_eq,← sum_erase_add _ _ (left_mem_Icc.mpr le),Icc_erase_left,abel px le,
    count_eq,count_eq]
  have g : (count a X:ℝ) / X ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<X),one_mul]
    exact count_le a X
  have t : 0 ≤ (count a N:ℝ) / N := by positivity
  have u := div_nonneg (indicator_range a X).1 (Nat.cast_nonneg (α := ℝ) X)
  linarith only [h₁,g,t,u]

/-- A quantitative counterpart of the lower natural density bound. -/
theorem low_prefix (cert : Table.Valid) {a : Stream} (hf : a.Free)
    {r : ℝ} (pr : 0 ≤ r) {X N : ℕ} (px : 0 < X) (le : X ≤ N)
    (large : 10000000000*r + 576885612206 <
      (10000000000*r-6146501964) * (Real.log (N:ℝ) - Real.log X)) :
    ∃ n ∈ Ico X N, (count a n:ℝ) < r * n := by
  by_contra! above
  have u := uniform_bound cert hf px le
  have l := lower_mass px le pr (a := a) above
  have pn : 0 < N := px.trans_le le
  rw [Real.log_div (by positivity) (by positivity)] at u
  linarith only [u,l,large]

end

end Greedy.Harmonic

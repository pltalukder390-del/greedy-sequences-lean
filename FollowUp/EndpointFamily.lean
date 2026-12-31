module

public import FollowUp.EndpointSharp

/-!
# The least uniform additive constant at every larger slope
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section

def constant (c : ℝ) := max 1 (3/2 - c * Real.log 2)

theorem mass_trivial (a : Stream) {x n : ℕ} (px : 0 < x) (le : x ≤ n) :
    mass a x n ≤ Real.log ((n:ℝ)/x) + 1/(x:ℝ) := by
  obtain _|x := x
  · omega
  rw [← wh_mass]
  refine le_trans ?_ (wh_window le)
  unfold harmonic wh
  exact sum_le_sum (fun i _ => div_le_div_of_nonneg_right (indicator_range a i).2
    (Nat.cast_nonneg i))

theorem sharp_family (cert : Verified) {a : Stream} (hf : a.Free)
    {c : ℝ} (hc : coefficient ≤ c) {x n : ℕ} (px : 0 < x) (le : x ≤ n) :
    mass a x n ≤ c * Real.log ((n:ℝ)/x) + constant c := by
  have coarse := mass_trivial a px le
  have pos : (0:ℝ) < (n:ℝ)/x := by
    have := px.trans_le le
    positivity
  have lo : 1 ≤ (n:ℝ)/x := (one_le_div (by positivity)).mpr (by exact_mod_cast le)
  have mono := mul_le_mul_of_nonneg_right hc (Real.log_nonneg lo)
  rcases le_or_gt 2 ((n:ℝ)/x) with long|short
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) long) (sub_nonneg.mpr hc)
    have g := sharp cert hf px le
    unfold optimum at g
    apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    linarith only [h,g]
  · apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    by_cases small : x=1
    · subst x
      have eq : n = 1 := by
        norm_num at short
        omega
      subst n
      simpa using coarse
    obtain ⟨_,_,_,_,s⟩ := obligations cert
    have high := (Real.log_le_log pos short.le).trans (logs s).two
    have h : 1/(x:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 2 ≤ x by omega))
    unfold coefficient at mono
    linarith only [h,high,coarse,mono]

theorem finite_family (cert : Verified) {A : Finset ℕ} (pos : ∀ y ∈ A, 0 < y)
    (free : ShortFree A) {c : ℝ} (hc : coefficient ≤ c) {x n : ℕ}
    (px : 0 < x) (le : x ≤ n) :
    (∑ i ∈ Icc x n ∩ A, (i:ℝ)⁻¹) ≤ c * Real.log ((n:ℝ)/x) + constant c := by
  classical
  have e : (Icc x n).filter (Tail.stream n pos).has = Icc x n ∩ A := by
    ext i
    rw [mem_filter,mem_inter]
    by_cases h : i ∈ Icc x n
    · rw [Tail.same n pos (mem_Icc.mp h).2]
    · simp [h]
  have g := sharp_family cert (Tail.free_stream n pos free) hc px le
  rwa [mass,e] at g

theorem optimal_family (cert : Verified) {c : ℝ} (hc : coefficient ≤ c) (b : ℝ) :
    (∀ a : Stream, a.Free → ∀ x n : ℕ, 0 < x → x ≤ n →
      mass a x n ≤ c * Real.log ((n:ℝ)/x) + b) ↔ constant c ≤ b := by
  constructor
  · intro h
    obtain ⟨a,hf,m⟩ := attained
    have u := h a hf 1 2 (by decide) (by decide)
    have v := h a hf 1 1 (by decide) (by decide)
    rw [Nat.cast_ofNat,Nat.cast_one,div_one] at u
    rw [optimum,div_one] at m
    apply max_le
    · rw [mass_eq,sum_Icc_succ_top (by decide : 1 ≤ 1+1),Icc_self,sum_singleton] at m
      rw [mass_eq,Icc_self,sum_singleton] at v
      norm_num at m v
      linarith only [v,m,(indicator_range a 2).2]
    · linarith only [u,m]
  · intro le a hf x n px h
    exact (sharp_family cert hf hc px h).trans (add_le_add_right le _)

end

end Greedy.Harmonic.EndPoint

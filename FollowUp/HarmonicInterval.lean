module

public import FollowUp.HarmonicScale

/-!
# From two signed prefix corrections to a uniform interval estimate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section

def accum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, f i

theorem accum_step (f : ℕ → ℝ) (n : ℕ) :
    accum f (n+1) = accum f n + f (n+1) :=
  sum_Ioc_succ_top (Nat.zero_le _) _

theorem abel {X N : ℕ} (px : 0 < X) (le : X ≤ N) (f : ℕ → ℝ) :
    ∑ i ∈ Ioc X N, f i / i =
      avg X N (accum f) + accum f N / N - accum f X / X := by
  induction N, le using Nat.le_induction with
  | base => simp [avg]
  | succ n hn ih =>
    have p : 0 < (n:ℝ) := by exact_mod_cast px.trans_le hn
    rw [sum_Ioc_succ_top hn,ih,avg_cut hn (Nat.le_succ n),accum_step]
    have e : avg n (n+1) (accum f) = weight n * accum f n := by simp [avg]
    rw [e,weight]
    push_cast
    ring

theorem recover {X N : ℕ} (px : 0 < X) (le : X ≤ N) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∑ i ∈ Icc X N, f i / i ≤ avg X N (accum f) + 1 := by
  rw [← sum_erase_add _ _ (left_mem_Icc.mpr le),Icc_erase_left,abel px le]
  have hn : (0:ℝ) < N := by exact_mod_cast px.trans_le le
  have upper : accum f N / N ≤ 1 := by
    rw [div_le_iff₀ hn,one_mul]
    calc
      _ ≤ ∑ _i ∈ Ioc 0 N, (1:ℝ) := sum_le_sum fun i _ => (hf i).2
      _ = (N:ℝ) := by simp [Nat.card_Ioc]
  have lower : f X / X ≤ accum f X / X := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact single_le_sum (f := f) (fun i _ => (hf i).1)
      (mem_Ioc.mpr ⟨px,le_rfl⟩)
  linarith only [lower,upper]

/-- All constants in this hypothesis are independent of the interval. -/
structure Envelope (f g h : ℕ → ℝ) (D C E B G : ℝ) : Prop where
  positive : 0 < D
  slope : 0 ≤ C
  error : 0 ≤ E
  twice : Slow g B
  thrice : Slow h G
  upper : ∀ n : ℕ, D * accum f n ≤ C * n + (g (2*n) - 2 * g n) +
    (h (3*n) - 3 * h n) + E

theorem interval {f g h : ℕ → ℝ} {D C E B G : ℝ}
    (env : Envelope f g h D C E B G) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    {X N : ℕ} (px : 0 < X) (le : X ≤ N) :
    D * (∑ i ∈ Icc X N, f i / i) ≤ C * Real.log ((N:ℝ)/X) + D + E + 10*B + 21*G := by
  have h₁ := avg_mono (N := N) px (u := fun n => D * accum f n)
    (v := fun n => C * n + (g (2*n) - 2 * g n) + (h (3*n) - 3 * h n) + E)
    (fun n _ => env.upper n)
  rw [avg_mul,avg_add,avg_add,avg_add,avg_mul,avg_sub,avg_sub,avg_mul,avg_mul] at h₁
  have h₂ := scale px le (by decide : 0 < 2) env.twice
  have h₃ := scale px le (by decide : 0 < 3) env.thrice
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_left (avg_linear px le) env.slope
  have h₅ := mul_le_mul_of_nonneg_left (recover px le hf) env.positive.le
  have hn : 0 < N := px.trans_le le
  rw [Real.log_div (by positivity) (by positivity)]
  linarith only [h₁,h₂,h₃,h₄,h₅,const_cap px le env.error]

end

end Greedy.Harmonic

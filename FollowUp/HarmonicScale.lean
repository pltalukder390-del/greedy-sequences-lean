module

public import FollowUp.HarmonicAverage

/-!
# Coarse and fine logarithmic averages under a dilation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section

/-- The two-sided bound permits signed prefix scores. Only a lower bound
on their increments is needed when changing the scale. -/
structure Slow (F : ℕ → ℝ) (B : ℝ) : Prop where
  pos : 0 ≤ B
  bound : ∀ n, |F n| ≤ n * B
  descent : ∀ a b : ℕ, a ≤ b → F a ≤ F b + ((b:ℝ) - a) * B

theorem scale_const {k n : ℕ} (pk : 0 < k) (pn : 0 < n) (c : ℝ) :
    k * avg (k*n) (k*(n+1)) (fun _ => c) = weight n * c := by
  rw [avg_const (Nat.mul_le_mul_left k (Nat.le_succ n)),weight]
  push_cast
  have p : (0:ℝ) < k := by exact_mod_cast pk
  have q : (0:ℝ) < n := by exact_mod_cast pn
  field_simp

theorem block {k n : ℕ} (pk : 0 < k) (pn : 0 < n)
    {F : ℕ → ℝ} {B : ℝ} (hs : Slow F B) :
    weight n * F (k*n) ≤ k * avg (k*n) (k*(n+1)) F + weight n * (k * B) := by
  have h : avg (k*n) (k*(n+1)) (fun _ => F (k*n)) ≤
      avg (k*n) (k*(n+1)) (fun j => F j + k * B) := by
    apply avg_mono (Nat.mul_pos pk pn)
    intro j hj
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    have small : (j:ℝ) ≤ ↑(k*n) + (k:ℝ) := by
      rw [Nat.mul_succ] at r
      exact_mod_cast r.le
    exact (hs.descent _ _ l).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hs.pos) _)
  have z := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
  rw [scale_const pk pn,avg_add,mul_add,scale_const pk pn] at z
  exact z

theorem coarse {X N k : ℕ} (px : 0 < X) (le : X ≤ N) (pk : 0 < k)
    {F : ℕ → ℝ} {B : ℝ} (hs : Slow F B) :
    avg X N (fun n => F (k*n)) ≤
      k * avg (k*X) (k*N) F + avg X N (fun _ => k * B) := by
  induction N, le using Nat.le_induction with
  | base => simp [avg]
  | succ n hn ih =>
    have g := block pk (px.trans_le hn) hs
    rw [avg_cut hn (Nat.le_succ n),avg_cut (Nat.mul_le_mul_left k hn)
      (Nat.mul_le_mul_left k (Nat.le_succ n)),avg_cut hn (Nat.le_succ n) (fun _ => k*B)]
    have single (f : ℕ → ℝ) : avg n (n+1) f = weight n * f n := by simp [avg]
    rw [single,single]
    linarith only [g,ih]

theorem const_cap {X N : ℕ} (px : 0 < X) (le : X ≤ N)
    {c : ℝ} (pc : 0 ≤ c) : avg X N (fun _ => c) ≤ c := by
  rw [avg_const le]
  have p : (1:ℝ) ≤ X := by exact_mod_cast px
  have q : (X:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ p
  exact mul_le_of_le_one_left pc (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)])

theorem endpoint {k X : ℕ} (pk : 0 < k) (px : 0 < X)
    {F : ℕ → ℝ} {B : ℝ} (hs : Slow F B) : |avg X (k*X) F| ≤ k * B := by
  have l : X ≤ k*X := by simpa using Nat.mul_le_mul_right X pk
  have p : (0:ℝ) < X := by exact_mod_cast px
  have b := hs.pos
  calc
    _ ≤ ∑ n ∈ Ico X (k*X), |weight n * F n| := abs_sum_le_sum_abs _ _
    _ ≤ avg X (k*X) (fun _ => (↑(k*X):ℝ) * B) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hx,hk⟩ := mem_Ico.mp hn
      have pw := weight_nonneg (px.trans_le hx)
      rw [abs_mul,abs_of_nonneg pw]
      apply mul_le_mul_of_nonneg_left _ pw
      exact (hs.bound n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) b)
    _ ≤ (X:ℝ)⁻¹ * (↑(k*X) * B) := by
      rw [avg_const l]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact sub_le_self _ (by positivity)
    _ = k * B := by push_cast; field_simp

theorem scale {X N k : ℕ} (px : 0 < X) (le : X ≤ N) (pk : 0 < k)
    {F : ℕ → ℝ} {B : ℝ} (hs : Slow F B) :
    avg X N (fun n => F (k*n)) - k * avg X N F ≤ (2*k+1) * k * B := by
  have l : X ≤ k*X := by simpa using Nat.mul_le_mul_right X pk
  have r : N ≤ k*N := by simpa using Nat.mul_le_mul_right N pk
  have eq := (avg_cut l (Nat.mul_le_mul_left k le) F).symm.trans (avg_cut le r F)
  have inc : avg (k*X) (k*N) F ≤ avg X N F + 2*k*B := by
    have h := (abs_le.mp (endpoint pk px hs)).1
    have t := (abs_le.mp (endpoint pk (px.trans_le le) hs)).2
    linarith only [eq,h,t]
  have small := const_cap px le (mul_nonneg (Nat.cast_nonneg k) hs.pos)
  have big := mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (α := ℝ) k)
  linarith only [small,big,coarse px le pk hs]

end

end Greedy.Harmonic

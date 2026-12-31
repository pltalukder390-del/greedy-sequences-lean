module

public import FollowUp.HarmonicInterval

/-!
# Abel summation from a moving endpoint and positive blocks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section

def wh (f : ℕ → ℝ) (x n : ℕ) := ∑ i ∈ Ioc x n, f i / i

theorem wh_add (f g : ℕ → ℝ) (x n : ℕ) :
    wh (fun i => f i + g i) x n = wh f x n + wh g x n := by
  simp only [wh,add_div,sum_add_distrib]

theorem wh_sub (f g : ℕ → ℝ) (x n : ℕ) :
    wh (fun i => f i - g i) x n = wh f x n - wh g x n := by
  simp only [wh,sub_div,sum_sub_distrib]

theorem wh_mul (c : ℝ) (f : ℕ → ℝ) (x n : ℕ) :
    wh (fun i => c * f i) x n = c * wh f x n := by
  simp only [wh,mul_div_assoc,mul_sum]

theorem wh_const (c : ℝ) (x n : ℕ) :
    wh (fun _ => c) x n = c * wh (fun _ => 1) x n := by
  simpa only [mul_one] using wh_mul c (fun _ => 1) x n

variable {x n k : ℕ} {f : ℕ → ℝ} {E : ℝ}

theorem carry (le : x ≤ n)
    (h : ∀ t, x ≤ t → (∑ i ∈ Ioc x t, f i) ≤ E) :
    wh f x n + (E - ∑ i ∈ Ioc x n, f i) / (n+1:ℝ) ≤ E / (x+1:ℝ) := by
  induction n, le using Nat.le_induction with
  | base => simp [wh]
  | succ n hn ih =>
    have r := sub_nonneg.mpr (h (n+1) (by omega))
    have p : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have u := div_le_div_of_nonneg_left r p (show (↑(n+1:ℕ):ℝ) ≤ ↑(n+1:ℕ)+1 by linarith)
    refine le_trans (add_le_add_right u _) (le_trans (le_of_eq ?_) ih)
    unfold wh
    rw [sum_Ioc_succ_top hn,sum_Ioc_succ_top hn]
    push_cast
    ring

theorem wh_bound (le : x ≤ n)
    (h : ∀ t, x ≤ t → (∑ i ∈ Ioc x t, f i) ≤ E) :
    wh f x n ≤ E / (x+1:ℝ) := by
  apply le_trans _ (carry le h)
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (h n le)) (by positivity))

def group (k : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ Ioc (k*(i-1)) (k*i), f j

theorem group_sum (k : ℕ) (f : ℕ → ℝ) (le : x ≤ n) :
    ∑ i ∈ Ioc x n, group k f i = ∑ j ∈ Ioc (k*x) (k*n), f j := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn,ih,group,Nat.add_sub_cancel]
    exact sum_Ioc_consecutive f (Nat.mul_le_mul_left k hn)
      (Nat.mul_le_mul_left k (Nat.le_succ n))

theorem wh_group (k : ℕ) (f : ℕ → ℝ) (pos : ∀ j, 0 ≤ f j) (le : x ≤ n) :
    wh (group k f) x n ≤ k * wh f (k*x) (k*n) := by
  have e := group_sum k (fun j => f j / (j:ℝ)) le
  unfold wh
  rw [← e,mul_sum]
  apply sum_le_sum
  intro i hi
  have pi : (0:ℝ) < i := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  unfold group
  rw [div_eq_mul_inv,sum_mul,mul_sum]
  simp only [← div_eq_mul_inv]
  apply sum_le_sum
  intro j hj
  have pj : (0:ℝ) < j := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hj).1
  have r : (j:ℝ) ≤ k*(i:ℝ) := by exact_mod_cast (mem_Ioc.mp hj).2
  rw [← mul_div_assoc,div_le_div_iff₀ pi pj]
  nlinarith only [mul_le_mul_of_nonneg_left r (pos j)]

theorem wh_diff (pk : 0 < k) (le : x ≤ n) (f : ℕ → ℝ) :
    wh f (k*x) (k*n) - wh f x n = wh f n (k*n) - wh f x (k*x) := by
  have l : x ≤ k*x := by simpa using Nat.mul_le_mul_right x pk
  have r : n ≤ k*n := by simpa using Nat.mul_le_mul_right n pk
  let F := fun i : ℕ => f i / (i:ℝ)
  have u := sum_Ioc_consecutive F l (Nat.mul_le_mul_left k le)
  have v := sum_Ioc_consecutive F le r
  unfold wh
  unfold F at u v
  linarith only [u,v]

end

end Greedy.Harmonic.EndPoint

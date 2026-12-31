module

public import FollowUp.EndpointLog
public import FollowUp.EndpointPotential

/-!
# A weighted inequality with explicit contributions at both ends
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section

def realVal (s : ℕ → ℤ) (i : ℕ) : ℝ := s i

theorem seg_real (s : ℕ → ℤ) (x n : ℕ) :
    (∑ j ∈ Ioc x n, realVal s j) = (segment s x n:ℝ) := by
  simp only [realVal,segment,Int.cast_sum]

def deviation (D R : ℝ) (f g h : ℕ → ℝ) (i : ℕ) :=
  D*f i - R - (group 2 g i - 2 * g i) - (group 3 h i - 3 * h i)

variable {a : Stream} {d : Sheet} {b : Margin} {P : Plot} {x n : ℕ}

theorem dev_bound (ok : Sound d b) (hf : a.Free) (le : x ≤ n) :
    ∑ i ∈ Ioc x n, deviation d.D (↑(d.cap 2 + d.cap 3 : ℤ)) (indicator a)
        (realVal (d.g a)) (realVal (raised d a)) i ≤ error d b := by
  have s := seg_estimate ok hf le
  have t := (Int.cast_le (R := ℝ)).mpr s
  simp only [deviation,sum_sub_distrib,← mul_sum,group_sum _ _ le,sum_const,
    Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub le,seg_real]
  have e : ∑ i ∈ Ioc x n, indicator a i = (segment (hit a) x n : ℝ) :=
    seg_real _ _ _
  rw [e]
  push_cast at t ⊢
  linarith only [t]

theorem dev_to_weight {f g h : ℕ → ℝ} {D R E : ℝ} (le : x ≤ n)
    (p : ∀ i, 0 ≤ g i) (q : ∀ i, 0 ≤ h i)
    (dev : ∀ t, x ≤ t → ∑ i ∈ Ioc x t, deviation D R f g h i ≤ E) :
    D * wh f x n + 2 * wh g x (2*x) ≤
      R * harmonic x n + E / (x+1:ℝ) + 2 * wh g n (2*n) + 3 * wh h n (3*n) := by
  have z := wh_bound le dev
  unfold deviation at z
  rw [wh_sub,wh_sub,wh_sub,wh_mul,wh_const,wh_sub,wh_mul,wh_sub,wh_mul] at z
  have b₂ := wh_group 2 g p le
  have b₃ := wh_group 3 h q le
  have c₂ := wh_diff (by decide : 0 < 2) le g
  have c₃ := wh_diff (by decide : 0 < 3) le h
  have l : 0 ≤ wh h x (3*x) :=
    sum_nonneg fun i _ => div_nonneg (q i) (Nat.cast_nonneg _)
  norm_num only [Nat.cast_ofNat] at b₂ b₃
  unfold harmonic
  linarith only [z,b₂,b₃,c₂,c₃,l]

theorem weighted (ok : Sound d b) (r : Rules d P) (hf : a.Free) (le : x ≤ n) :
    d.D * wh (indicator a) x n + 2 * wh (realVal (d.g a)) x (2*x) ≤
      (↑(d.cap 2+d.cap 3:ℤ):ℝ) * harmonic x n + error d b / (x+1:ℝ) +
      2 * wh (realVal (d.g a)) n (2*n) + 3 * wh (realVal (raised d a)) n (3*n) := by
  apply dev_to_weight le _ _ (fun _ h => dev_bound ok hf h)
  · intro i
    unfold realVal
    exact_mod_cast g_nonneg ok r hf i
  · intro i
    unfold realVal
    exact_mod_cast h_nonneg ok r a i

theorem tab_bound {s : ℕ → ℤ} {A K : ℤ} {k : ℕ} (pa : 0 ≤ A) (pk : 0 < k) (pn : 0 < n)
    (h : ∀ t, n ≤ t → segment s n t ≤ ((t:ℤ)-n)*A + K) :
    wh (realVal s) n (k*n) ≤ (A:ℝ) * Real.log k + K/(n+1:ℝ) := by
  have h' (t : ℕ) (ht : n ≤ t) :
      ∑ i ∈ Ioc n t, realVal s i ≤ ((t:ℝ)-n)*A + K := by
    rw [seg_real]
    exact_mod_cast h t ht
  refine (wh_affine (Nat.le_mul_of_pos_left n pk) h').trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (wh_dilate pk pn)
    (by exact_mod_cast pa)) _

structure Logs : Prop where
  two : Real.log 2 ≤ 694/1000
  three : Real.log 3 ≤ 1099/1000

theorem wh_mass (a : Stream) (x n : ℕ) :
    wh (indicator a) x n = mass a (x+1) n := by
  rw [mass_eq,wh]
  have e : Ioc x n = Icc (x+1) n := by ext i; simp only [mem_Ioc,mem_Icc]; omega
  rw [e]

theorem weighted_long {T : Array ℤ} (ok : Sound (Table.sheet T) Table.margin)
    (r : Rules (Table.sheet T) P) (logs : Logs) (hf : a.Free)
    (big : 143 ≤ x) (le : x+1 ≤ n) :
    10000000000 * mass a (x+1) n +
      2 * wh (realVal ((Table.sheet T).g a)) x (2*x) ≤
      6146501964 * Real.log ((n:ℝ)/↑(x+1:ℕ)) + 6630000000 := by
  have pn : 0 < n := by omega
  have z := weighted ok r hf (show x ≤ n by omega)
  have gu := tab_bound (A := 2560000000) (K := 10000000000) (by decide)
    (by decide : 0 < 2) pn (s := (Table.sheet T).g a) (fun _ h => g_end ok r hf h)
  have hu := tab_bound (A := 370000000) (K := 1320000000) (by decide)
    (by decide : 0 < 3) pn (s := raised (Table.sheet T) a) (fun _ h => h_end ok r hf h)
  have e : error (Table.sheet T) Table.margin = 236317780238 := by
    norm_num [error,Table.sheet,Table.margin]
  obtain ⟨scale,cap,_⟩ := Table.numbers T
  rw [scale,cap,e,wh_mass] at z
  have h := wh_window le
  have u : (144:ℝ) ≤ (x:ℝ)+1 := by exact_mod_cast (show 144 ≤ x+1 by omega)
  have v : (144:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 144 ≤ n+1 by omega)
  have p := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 236317780238) (by norm_num) u
  have q := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10000000000) (by norm_num) v
  have s := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1320000000) (by norm_num) v
  have small := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 144) u
  push_cast at z gu hu h ⊢
  linarith only [z,gu,hu,h,p,q,s,small,logs.two,logs.three]

end

end Greedy.Harmonic.EndPoint

module

public import FollowUp.PhaseScale

/-!
# Pointwise two-sided power bounds with an optimal lower coefficient
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem floor_scale (m : ℕ) (large : 8*(10*(L:ℤ))^m≤a j+5) :
    3^m*(30*(L:ℤ)-18)≤2^m*(height L a j+(20*(L:ℤ)-9)) := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero,mul_one] at large
    have := (initial r).2.2
    have l : 2≤j := r.inc.le_iff_le.mp (by omega)
    have := floor_height r l
    simp only [pow_zero,one_mul]
    omega
  | succ m ih =>
    rw [pow_succ] at large
    have l : 12≤j := by
      have := one_le_pow₀ (show 1≤10*(L:ℤ) by omega) (n:=m)
      have v := mul_le_mul_of_nonneg_right this (show 0≤10*(L:ℤ) by omega)
      apply r.inc.le_iff_le.mp
      rw [(at_25 r).2]
      linarith only [large,v,h]
    obtain ⟨i,_,e,f⟩ := parent r l
    have le : 8*(10*(L:ℤ))^m≤a i+5 := by
      apply le_of_mul_le_mul_left _ (show 0<10*(L:ℤ) by omega)
      linarith only [large,e]
    have g := shift_bound h i
    have v := mul_le_mul_of_nonneg_left (show
      3*height L a i+(20*(L:ℤ)-9)≤2*height L a j by omega)
      (show 0≤(2:ℤ)^m by positivity)
    rw [pow_succ,pow_succ]
    linarith only [ih le,v]

theorem floor_count (m : ℕ) (large : 8*(10*L)^m≤n+5) :
    3^m*(70*(L:ℤ)-30)≤2^m*disc L a n := by
  cases m with
  | zero =>
    rw [pow_zero,mul_one] at large
    simpa using (tail_minimum r (n:=n) (by omega)).1
  | succ m =>
    have lt : 3≤n := by
      have := one_le_pow₀ (show 1≤10*L by omega) (n:=m+1)
      omega
    obtain ⟨j,_,hi,d⟩ := next_term r lt
    have l : 8*(10*(L:ℤ))^(m+1)≤a j+5 := by
      have u : (↑(8*(10*L)^(m+1):ℕ):ℤ)≤(n:ℤ)+5 := by omega
      push_cast at u
      omega
    have base := floor_scale r (m+1) l
    have c := lower_term r j
    have p := mul_nonneg (show 0≤40*(L:ℤ) by omega) (sub_nonneg.mpr hi)
    have b := mul_le_mul_of_nonneg_left
      (show 5*height L a j+20*(L:ℤ)≤disc L a n by omega)
      (show 0≤(2:ℤ)^(m+1) by positivity)
    have e := mul_le_mul_of_nonneg_left (show 2*(80*(L:ℤ)-45)≤3*(80*L-60) by omega)
      (show 0≤(2:ℤ)^m by positivity)
    have f := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by decide : (0:ℤ)≤2) (by decide : (2:ℤ)≤3) m)
      (show 0≤80*(L:ℤ)-60 by omega)
    rw [pow_succ,pow_succ] at base
    rw [pow_succ] at b
    rw [pow_succ,pow_succ]
    linarith only [base,b,e,f]

theorem ceiling_count (m : ℕ) (lo : 3≤n) (small : n+5≤8*(10*L)^(m+1)) :
    2^m*(disc L a n+500*(L:ℤ)+15)≤3^m*(1260*(L:ℤ)) := by
  obtain ⟨i,x,y⟩ := r.bracket (x:=(n:ℤ)-1) (by omega)
  have l : a i≤8*(10*(L:ℤ))^(m+1) := by
    have t : (n:ℤ)+5≤(↑(8*(10*L)^(m+1):ℕ):ℤ) := by omega
    push_cast at t
    omega
  have z := ceiling_scale r (j:=i) (m+1) l
  have w := mul_le_mul_of_nonneg_left (gaps r i) (show 0≤20*(L:ℤ) by omega)
  have f : disc L a n≤5*height L a i+160*(L:ℤ)-15 := by
    have v := mul_le_mul_of_nonneg_left x (show 0≤40*(L:ℤ) by omega)
    have e := at_term r i
    rw [disc,before r,Int.toNat_of_nonneg (r.pos i).le] at e
    rw [disc,counted r (i:=i) (by omega) (by omega)]
    linarith only [w,v,e]
  have e := mul_le_mul_of_nonneg_left f (show 0≤(2:ℤ)^m by positivity)
  rw [pow_succ,pow_succ] at z
  linarith only [e,z]

end Greedy.Switch.Phase

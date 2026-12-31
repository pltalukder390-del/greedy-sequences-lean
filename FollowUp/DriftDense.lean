module

public import FollowUp.DriftRatio

/-!
# Approximating a rational interval by powers of independent bases
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {r s A B u v y k : ℕ}

theorem overtake (ap : 0<A) (lt : A<B) (n : ℕ) :
    ∃ m : ℕ, n*A^m≤B^m := by
  let m := A*n
  have t : (A+m)*A^m≤A*B^m := by
    exact_mod_cast spread (p:=(A:ℤ)) (t:=(B:ℤ)) (by omega) (by omega) m
  refine ⟨m,Nat.le_of_mul_le_mul_left ?_ ap⟩
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show A*n≤A+m by unfold m; omega)).trans t

/-- On the first crossing the overshoot is no worse than B/A. -/
theorem cross (ap : 0<A) (lt : A<B) (vp : 0<v) (start : v≤u)
    (small : y*B≤(y+1)*A) :
    ∃ m : ℕ, u*A^m≤v*B^m ∧ y*(v*B^m)≤(y+1)*(u*A^m) := by
  have pos : ∃ m : ℕ, u*A^m≤v*B^m := by
    obtain ⟨m,h⟩ := overtake ap lt u
    exact ⟨m,h.trans (Nat.le_mul_of_pos_left _ vp)⟩
  let n := Nat.find pos
  have e : u*A^n≤v*B^n := Nat.find_spec pos
  refine ⟨n,e,?_⟩
  cases eq : n with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,mul_one]
    exact Nat.mul_le_mul (by omega) start
  | succ l =>
    have b : v*B^l≤u*A^l := le_of_not_ge
      (Nat.find_min pos (show l<n by omega))
    rw [pow_succ,pow_succ]
    have m := Nat.mul_le_mul small b
    linarith only [m]

/-- A one-sided approximation. No logarithm or equidistribution result is needed. -/
theorem locate (hr : 1<r) (hs : 1<s) (nc : ¬Common r s) (kp : 0<k) (le : k≤y) :
    ∃ a b : ℕ, y*s^b≤k*r^a ∧ k*r^a≤(y+1)*s^b := by
  obtain ⟨a,b,ne,up,down⟩ := close hr hs nc y
  rcases lt_or_gt_of_ne ne with lt|lt
  · have big : y+1≤k*r^y :=
      (Nat.lt_two_pow_self (n:=y)).trans_le
        ((Nat.pow_le_pow_left hr y).trans (Nat.le_mul_of_pos_left _ kp))
    obtain ⟨m,w,z⟩ := cross (by positivity) lt (Nat.zero_lt_succ y) big down
    refine ⟨y+a*m,b*m,?_,?_⟩
    · rw [pow_add,pow_mul,pow_mul]
      apply Nat.le_of_mul_le_mul_left _ (show 0<y+1 by omega)
      linarith only [z]
    rw [pow_add,pow_mul,pow_mul,← mul_assoc]
    exact w
  obtain ⟨m,w,z⟩ := cross (by positivity) lt kp le up
  refine ⟨a*m,b*m,?_,?_⟩
  · rw [pow_mul,pow_mul]
    exact w
  rw [pow_mul,pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0<y by omega)
  linarith only [z]

end Greedy.Drift

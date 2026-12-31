module

public import FollowUp.OrderStep

/-!
# A finite descent in the indices bounds every record gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

variable {F Q : Form} {a : ℕ → ℤ} {w m M D A l : ℕ} {p G H : ℤ}

theorem walk (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (e : length w Q.d m M=H)
    (c : Criterion Q D) (aa : 2≤A) (size : (D:ℤ)*(mass Q+Q.last)≤A)
    (s i : ℕ) (left : l+Q.d*s≤i) (right : i≤l+M)
    (past : ∀ j<i, diff a j≤G) (huge : (A:ℤ)^s*H<diff a i) :
    part a l i+s/(A:ℝ)≤1 := by
  induction s generalizing i with
  | zero => simpa using (part_range r.inc (show l≤i by omega)).2
  | succ s ih =>
    have aZ : 2≤(A:ℤ) := by omega
    have lift : (A:ℤ)*H≤(A:ℤ)^(s+1)*H := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      rw [pow_succ]
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1≤(A:ℤ) by omega) (n:=s))
        (show 0≤(A:ℤ) by omega)
    have scale := lift.trans huge.le
    have long : H+length w Q.d m M≤diff a i := by
      rw [e]
      linarith [mul_le_mul_of_nonneg_right aZ hh.le]
    obtain ⟨_,k,eq,load⟩ := needed room r unit wide z hp low cap hh past right long
    rw [e] at load
    rw [Nat.mul_succ] at left
    obtain ⟨j,first,prior,rise,big⟩ :=
      advance c r.inc wide z (by omega : 0<A) size (by omega) eq scale load
    have up : diff a i < (A:ℤ)*diff a j := by exact_mod_cast big
    have more : (A:ℤ)^s*H<diff a j := by
      apply lt_of_mul_lt_mul_left _ (show 0≤(A:ℤ) by omega)
      calc
        _ = (A:ℤ)^(s+1)*H := by ring
        _ < _ := huge.trans up
    have endp := ih j (by omega) (by omega) (fun v hv => past v (hv.trans prior)) more
    rw [Nat.cast_succ,add_div]
    linarith

theorem capped (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (c : Criterion Q D) (aa : 2≤A) (size : (D:ℤ)*(mass Q+Q.last)≤A)
    (e : length w Q.d m (Q.d*(A+1))=H)
    (scale : G=(A:ℤ)^(A+1)*H) (n : ℕ) : diff a n≤G := by
  induction n using Nat.strong_induction_on with
  | ind n past =>
    by_contra! huge
    let l := n-Q.d*(A+1)
    have right : n≤l+Q.d*(A+1) := by unfold l; omega
    have aZ : 2≤(A:ℤ) := by omega
    have lift : 2*H≤G := by
      rw [scale,pow_succ]
      have v : (A:ℤ)≤(A:ℤ)^A*A := by
        simpa using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (show 1≤(A:ℤ) by omega) (n:=A)) (show 0≤(A:ℤ) by omega)
      exact mul_le_mul_of_nonneg_right (aZ.trans v) hh.le
    have pos := (needed room r unit wide z hp low cap hh past right (by omega)).1
    have left : l+Q.d*(A+1)≤n := by unfold l at *; omega
    have bound := walk room r unit wide z hp low cap hh e c aa size (A+1) n left right past
      (scale ▸ huge)
    have nn := (part_range r.inc (show l≤n by omega)).1
    have ar : (0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
    have more : (1:ℝ)<↑(A+1)/(A:ℝ) := by
      rw [lt_div_iff₀ ar,Nat.cast_succ]
      linarith
    linarith

end Greedy.Mixed.Ordered

module

public import FollowUp.OrderRatio
public import FollowUp.OrderTail

/-!
# One earlier gap must occupy a larger fraction of its span
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

variable {Q : Form} {D A k l i : ℕ} {a : ℕ → ℤ} {E : ℤ}

theorem rise_part (inc : StrictMono a) {j : ℕ}
    (left : l≤j) (right : j≤i) (aa : 0<A)
    (large : part a l i*span a l j+span a l i/A<(diff a j:ℝ)) :
    part a l i+1/(A:ℝ)<part a l j ∧ (diff a i:ℝ)<A*diff a j := by
  have pos := span_zero inc left
  have ha : 0<(A:ℝ) := by exact_mod_cast aa
  have spread : span a l j≤span a l i := by
    unfold span
    have p : (a (j+1):ℝ)≤a (i+1) := by exact_mod_cast inc.monotone (Nat.succ_le_succ right)
    linarith
  have nonneg := mul_nonneg (part_range inc (left.trans right)).1 pos.le
  constructor
  · rw [← mul_lt_mul_iff_left₀ pos,part_mul inc left,add_mul,one_div,inv_mul_eq_div]
    exact lt_of_le_of_lt
      (add_le_add (le_refl _) (div_le_div_of_nonneg_right spread ha.le)) large
  have size : span a l i/A<(diff a j:ℝ) := by linarith
  have le : (a l:ℝ)≤a i := by exact_mod_cast inc.monotone (left.trans right)
  linarith [(div_lt_iff₀ ha).mp size,split a l i]

theorem advance (c : Criterion Q D) (inc : StrictMono a)
    (wide : 0<Q.d) (z : 0<Q.last)
    (aa : 0<A) (size : (D:ℤ)*(mass Q+Q.last)≤A)
    (start : l≤k) (eq : k+Q.d=i+1)
    (scale : (A:ℤ)*E≤diff a i)
    (need : Q.last*diff a i + (a i-a l) <
      loadSum Q a k (Q.d-1) + Q.last*E) :
    ∃ j, k≤j ∧ j<i ∧ part a l i + 1/(A:ℝ)<part a l j ∧
      (diff a i:ℝ)<A*diff a j := by
  have li : l≤i := by omega
  have ha : 0<(A:ℝ) := by exact_mod_cast aa
  let t := part a l i
  let e := span a l i/A
  by_cases sh : ∀ u<Q.d-1, (diff a (k+u):ℝ)≤t*span a l (k+u)+e
  · exfalso
    have bound := load (Q:=Q) (m:=Q.d-1) (k:=k) (l:=l) (part_range inc li).1
      (show 0≤e from (div_pos (span_zero inc li) ha).le) inc sh
    rw [show k+(Q.d-1)=i by omega] at bound
    have ma : weight Q (Q.d-1)=mass Q := rfl
    rw [ma] at bound
    have ne : (Q.last:ℝ)*diff a i+((a i:ℝ)-a l) <
        (loadSum Q a k (Q.d-1):ℝ)+(Q.last:ℝ)*E := by exact_mod_cast need
    have le : (E:ℝ)≤e := by
      have h : (A:ℝ)*E≤(diff a i:ℝ) := by exact_mod_cast scale
      have nn : (a l:ℝ)≤a i := by exact_mod_cast inc.monotone li
      apply (le_div_iff₀ ha).mpr
      linarith [split a l i]
    have zz : (0:ℝ)<Q.last := by exact_mod_cast z
    apply contradict_margin c inc li aa size
    unfold e at le bound
    linarith [mul_le_mul_of_nonneg_left le zz.le]
  push Not at sh
  obtain ⟨u,hu,huge⟩ := sh
  exact ⟨k+u,by omega,by omega,rise_part inc (by omega) (by omega) aa huge⟩

end Greedy.Mixed.Ordered

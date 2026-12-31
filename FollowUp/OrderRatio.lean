module

public import FollowUp.OrderLoad

/-!
# Controlling the fraction of a span occupied by its last gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

def margin (Q : Form) (t : ℝ) :=
  (Q.last:ℝ)*t + (1-t) - env Q t (Q.d-1)*(1-t)

structure Criterion (Q : Form) (D : ℕ) : Prop where
  pos : 0<D
  gap : ∀ t : ℝ, 0≤t → t≤1 → 1≤D*margin Q t

def span (a : ℕ → ℤ) (l i : ℕ) : ℝ := (a (i+1):ℝ)-a l

noncomputable def part (a : ℕ → ℤ) (l i : ℕ) : ℝ := (diff a i:ℝ)/span a l i

variable {Q : Form} {a : ℕ → ℤ} {D A l i : ℕ}

theorem split (a : ℕ → ℤ) (l i : ℕ) :
    span a l i=(a i:ℝ)-a l+(diff a i:ℝ) := by
  unfold span diff
  push_cast
  ring

theorem span_zero (inc : StrictMono a) (h : l≤i) :
    0<span a l i := by
  exact sub_pos.mpr (by exact_mod_cast inc (show l<i+1 by omega))

theorem diff_pos (inc : StrictMono a) (i : ℕ) : 0<(diff a i:ℝ) := by
  unfold diff
  push_cast
  exact sub_pos.mpr (by exact_mod_cast inc (show i<i+1 by omega))

theorem part_range (inc : StrictMono a) (h : l≤i) :
    0≤part a l i ∧ part a l i≤1 := by
  have pos := span_zero inc h
  have nn : (a l:ℝ)≤a i := by exact_mod_cast inc.monotone h
  rw [part]
  refine ⟨(div_pos (diff_pos inc _) pos).le,(div_le_iff₀ pos).mpr ?_⟩
  linarith [split a l i]

theorem part_mul (inc : StrictMono a) (h : l≤i) :
    part a l i*span a l i=(diff a i:ℝ) :=
  div_mul_cancel₀ _ (span_zero inc h).ne'

theorem margin_estimate (c : Criterion Q D) (inc : StrictMono a) (h : l≤i) :
    span a l i ≤ D*((Q.last:ℝ)*diff a i +
      ((a i:ℝ)-a l)-env Q (part a l i) (Q.d-1)*((a i:ℝ)-a l)) := by
  obtain ⟨p,n⟩ := part_range inc h
  have bound := mul_le_mul_of_nonneg_right (c.gap _ p n) (span_zero inc h).le
  have v : (1-part a l i)*span a l i=(a i:ℝ)-a l := by
    linarith [split a l i,part_mul inc h]
  rw [margin,one_mul,mul_assoc,sub_mul,add_mul,mul_assoc,part_mul inc h,v,
    mul_assoc,v] at bound
  exact bound

theorem contradict_margin (c : Criterion Q D) (inc : StrictMono a)
    (h : l≤i) (aa : 0<A)
    (size : (D:ℤ)*(mass Q+Q.last)≤A)
    (bad : (Q.last:ℝ)*diff a i + ((a i:ℝ)-a l) <
      env Q (part a l i) (Q.d-1)*((a i:ℝ)-a l) +
        ((mass Q:ℝ)+Q.last)*(span a l i/A)) : False := by
  have left := margin_estimate c inc h
  have bigger : (D:ℝ)*((mass Q:ℝ)+Q.last)≤A := by exact_mod_cast size
  have p : 0<(A:ℝ) := by exact_mod_cast aa
  have s := mul_le_mul_of_nonneg_right bigger (div_pos (span_zero inc h) p).le
  rw [mul_div_cancel₀ _ p.ne'] at s
  have u := mul_lt_mul_of_pos_left bad (show (0:ℝ)<D by exact_mod_cast c.pos)
  linarith

end Greedy.Mixed.Ordered

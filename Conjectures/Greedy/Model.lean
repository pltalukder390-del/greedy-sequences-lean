module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Signed greedy avoidance

Hoàng Xuân Thanh, *Greedy Sequences Avoiding Linear Expressions*, v2.1,
Definition 1.1.  We index the sequence from 0, so `a 0 = 1`.  The coefficient
vector has `d + 1` entries.  Only `c 0, ..., c (d-1)` and `last` are read.
No assumption on the sign of any of these entries is made.  The extra
nonvanishing condition on the first coefficient in the book is unnecessary.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy

structure Form where
  d : ℕ
  c : ℕ → ℤ
  last : ℤ
  last_ne : last ≠ 0

namespace Form

def slope (F : Form) : ℤ := (∑ i ∈ range F.d, F.c i) + F.last

def cost (F : Form) : ℤ := (∑ i ∈ range F.d, |F.c i|) + |F.last|

def trial (F : Form) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) : ℤ :=
  (∑ i ∈ range F.d, F.c i * a (k + i)) + F.last * x

def value (F : Form) (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  F.trial a k (a (k + F.d))

/-- In order, rules (R1), (R2), (R3) at the step that selects term k+d. -/
def Legal (F : Form) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) : Prop :=
  (∀ i < k, F.value a i ≠ x) ∧
  F.trial a k x ≠ x ∧
  ∀ i < k + F.d, F.trial a k x ≠ a i

instance legalDecidable (F : Form) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) : Decidable (F.Legal a k x) := by
  unfold Legal
  infer_instance

/-- An infinite run, including minimality, with no tacit density or gap hypothesis.
The `d = 0` case is allowed by using 0 as the predecessor of the first term. -/
structure Run (F : Form) (a : ℕ → ℤ) : Prop where
  init : ∀ i < F.d, a i = (i : ℤ) + 1
  first : 0 < a 0
  inc : StrictMono a
  accepts : ∀ k, F.Legal a k (a (k + F.d))
  least : ∀ k x, (if k + F.d = 0 then 0 else a (k + F.d - 1)) < x →
    F.Legal a k x → a (k + F.d) ≤ x

variable {F : Form} {a : ℕ → ℤ}

theorem cost_nonneg (F : Form) : 0 ≤ F.cost := by
  unfold cost
  exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

theorem Run.growth (h : F.Run a) (i : ℕ) : (i : ℤ) + 1 ≤ a i := by
  induction i with
  | zero => simpa using (show 1 ≤ a 0 by have := h.first; omega)
  | succ i ih => have hi : a i < a (i+1) := h.inc (by omega); omega

theorem Run.pos (h : F.Run a) (i : ℕ) : 0 < a i := by
  have := h.growth i
  omega

/-- A window evaluated at its first term, with a possibly tentative last term. -/
theorem trial_error (h : StrictMono a) (k : ℕ) (x : ℤ) (hx : a k ≤ x)
    (hx' : ∀ i < F.d, a (k+i) ≤ x) :
    |F.trial a k x - F.slope * a k| ≤ F.cost * (x - a k) := by
  have rewrite_sum :
      F.trial a k x - F.slope * a k =
        (∑ i ∈ range F.d, F.c i * (a (k+i) - a k)) + F.last * (x - a k) := by
    simp only [trial, slope, add_mul, sum_mul, mul_sub, sum_sub_distrib]
    ring
  rw [rewrite_sum, cost, add_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (h.monotone (Nat.le_add_right k i)))]
    exact mul_le_mul_of_nonneg_left (by have := hx' i (mem_range.mp hi); omega) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx)]

theorem value_error (h : StrictMono a) (k : ℕ) :
    |F.value a k - F.slope * a k| ≤ F.cost * (a (k+F.d) - a k) :=
  trial_error h k _ (h.monotone (by omega)) (fun i hi => h.monotone (by omega))

theorem trial_injective (F : Form) (a : ℕ → ℤ) (k : ℕ) :
    Function.Injective (F.trial a k) := by
  intro x y h
  exact mul_left_cancel₀ F.last_ne (add_left_cancel h)

/-- A fixed point of a nonidentity trial map is unique. -/
theorem fixed_unique {k : ℕ} {x y z : ℤ} (ha : F.trial a k z ≠ z)
    (hx : F.trial a k x = x) (hy : F.trial a k y = y) : x = y := by
  unfold trial at hx hy ha
  by_cases hc : F.last = 1
  · rw [hc, one_mul] at hx ha
    exfalso
    apply ha
    linarith
  · have hz : (F.last - 1) * (x-y) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc))

/-- No completed forbidden value occurs anywhere in the accepted sequence. -/
theorem Run.avoids (h : F.Run a) (k i : ℕ) : F.value a k ≠ a i := by
  rcases lt_trichotomy i (k + F.d) with hi | hi | hi
  · exact (h.accepts k).2.2 i hi
  · rw [hi]
    exact (h.accepts k).2.1
  · obtain ⟨j, hj⟩ : ∃ j, i = j + F.d := ⟨i-F.d, by omega⟩
    rw [hj]
    exact (h.accepts j).1 k (by omega)

/-- Legality depends only on the accepted prefix, never on a future term. -/
theorem Legal.transfer {b : ℕ → ℤ} {k : ℕ} {x : ℤ} (h : F.Legal a k x)
    (same : ∀ i < k+F.d, a i = b i) : F.Legal b k x := by
  have ht (j : ℕ) (hj : j ≤ k) (z : ℤ) : F.trial a j z = F.trial b j z := by
    unfold trial
    congr 1
    exact sum_congr rfl (fun i hi => by rw [same _ (by have := mem_range.mp hi; omega)])
  refine ⟨?_, by rw [← ht k le_rfl]; exact h.2.1, ?_⟩
  · intro j hj
    unfold value
    rw [← ht j hj.le, ← same (j+F.d) (by omega)]
    exact h.1 j hj
  · intro i hi
    rw [← ht k le_rfl, ← same i hi]
    exact h.2.2 i hi

/-- The least-candidate rule is deterministic. -/
theorem Run.unique {b : ℕ → ℤ} (ha : F.Run a) (hb : F.Run b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < F.d
    · rw [ha.init n hn, hb.init n hn]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+F.d := ⟨n-F.d, by omega⟩
    have low {u v : ℕ → ℤ} (hv : F.Run v) (hs : ∀ i < k+F.d, u i = v i) :
        (if k+F.d = 0 then 0 else u (k+F.d-1)) < v (k+F.d) := by
      split
      · exact hv.pos _
      · rw [hs _ (by omega)]
        exact hv.inc (by omega)
    have rev := fun i hi => (ih i hi).symm
    exact le_antisymm (ha.least k _ (low hb ih) ((hb.accepts k).transfer rev))
      (hb.least k _ (low ha rev) ((ha.accepts k).transfer ih))

/-- A uniform bound on the rise over any interval from a one-step bound. -/
theorem rise {p : ℕ → ℤ} {x : ℕ} {B : ℤ} (w : ℕ)
    (hs : ∀ j, x ≤ j → j < x+w → p (j+1) - p j ≤ B) :
    p (x+w) - p x ≤ (w : ℤ)*B := by
  induction w with
  | zero => simp
  | succ w ih =>
    have ht := ih (fun j hj hj' => hs j hj (by omega))
    have hl := hs (x+w) (by omega) (by omega)
    rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
    omega

end Form
end Greedy

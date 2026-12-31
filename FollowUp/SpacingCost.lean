module

public import FollowUp.SpacingGrid

/-!
# Excess above the minimum spacing at individual coordinates
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def cost (F : Form) (a : ℕ → ℤ) (i j : ℕ) : ℤ :=
  F.c j * (a (i+1+j) - a (i+j) - 1)

def lastCost (F : Form) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  F.last * (a (i+1+F.d) - a (i+F.d) - 1)

variable {F : Form} {a : ℕ → ℤ} {i j : ℕ}

theorem cost_sum (F : Form) (a : ℕ → ℤ) (i : ℕ) :
    (∑ j ∈ range F.d, cost F a i j) + lastCost F a i =
      F.value a (i+1) - F.value a i - F.slope := by
  simp only [cost,lastCost,Form.value,Form.trial,Form.slope,mul_sub,mul_one,sum_sub_distrib]
  ring

theorem cost_nonneg (p : Positive F) (inc : StrictMono a) (i : ℕ) (hj : j ∈ range F.d) :
    0 ≤ cost F a i j := by
  have := inc (show i+j < i+1+j by omega)
  exact mul_nonneg (p.nonneg j (mem_range.mp hj)) (by omega)

theorem last_nonneg (p : Positive F) (inc : StrictMono a) (i : ℕ) :
    0 ≤ lastCost F a i := by
  have := inc (show i+F.d < i+1+F.d by omega)
  exact mul_nonneg p.last.le (by omega)

theorem tight_step (p : Positive F) (inc : StrictMono a)
    (eq : F.value a (i+1) = F.value a i + F.slope) :
    a (i+1+F.d) = a (i+F.d)+1 ∧
    ∀ j < F.d, 0 < F.c j → a (i+1+j) = a (i+j)+1 := by
  have nonneg := fun j hj => cost_nonneg p inc i (j := j) hj
  have lo := sum_nonneg nonneg
  have hi := last_nonneg p inc i
  have e := cost_sum F a i
  have el : lastCost F a i = 0 := by omega
  have es := (sum_eq_zero_iff_of_nonneg nonneg).mp (show ∑ j ∈ range F.d, cost F a i j = 0 by omega)
  constructor
  · have := (mul_eq_zero.mp el).resolve_left p.last.ne'
    omega
  intro j l c
  have := (mul_eq_zero.mp (es j (mem_range.mpr l))).resolve_left c.ne'
  omega

theorem tight_first (p : Positive F) (inc : StrictMono a)
    (eq : F.value a (i+1) = F.value a i + F.slope) : a (i+1) = a i+1 :=
  (tight_step p inc eq).2 0 p.wide p.first

end Greedy.Spacing

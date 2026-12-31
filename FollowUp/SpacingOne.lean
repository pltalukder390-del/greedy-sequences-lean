module

public import FollowUp.SpacingRigidity

/-!
# One unit of excess singles out exactly one coordinate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def coeff (F : Form) (j : ℕ) := if j = F.d then F.last else F.c j

def fee (F : Form) (a : ℕ → ℤ) (i j : ℕ) := coeff F j * (a (i+1+j)-a (i+j)-1)

variable {F : Form} {a : ℕ → ℤ} {i j : ℕ}

theorem fee_sum (F : Form) (a : ℕ → ℤ) (i : ℕ) :
    ∑ j ∈ range (F.d+1), fee F a i j = F.value a (i+1)-F.value a i-F.slope := by
  rw [sum_range_succ,← cost_sum]
  congr 1
  · refine sum_congr rfl fun j h => ?_
    rw [fee,coeff,ite_eq_right (mem_range.mp h).ne,cost]
  simp [fee,coeff,lastCost]

theorem coeff_nonneg (p : Positive F) (l : j ≤ F.d) : 0 ≤ coeff F j := by
  rw [coeff]
  split
  · exact p.last.le
  exact p.nonneg _ (by omega)

theorem unique_unit {s : Finset ℕ} (f : ℕ → ℤ) (nn : ∀ j ∈ s, 0 ≤ f j)
    (one : ∑ j ∈ s, f j = 1) :
    ∃ j ∈ s, f j = 1 ∧ ∀ t ∈ s, t ≠ j → f t = 0 := by
  have somePos : ∃ j ∈ s, 0 < f j := by
    by_contra! neg
    have := sum_nonpos neg
    omega
  obtain ⟨j,m,l⟩ := somePos
  have eq := add_sum_erase s f m
  have nonneg (t : ℕ) (e : t ∈ s.erase j) := nn t (mem_erase.mp e).2
  have := sum_nonneg nonneg
  refine ⟨j,m,by omega,?_⟩
  intro t h ne
  exact (sum_eq_zero_iff_of_nonneg nonneg).mp (by omega) t (mem_erase.mpr ⟨ne,h⟩)

theorem single_extra (p : Positive F) (inc : StrictMono a)
    (eq : F.value a (i+1) = F.value a i + F.slope + 1) :
    ∃ j ≤ F.d, coeff F j = 1 ∧ a (i+1+j) = a (i+j)+2 ∧
      ∀ t ≤ F.d, t ≠ j → 0 < coeff F t → a (i+1+t) = a (i+t)+1 := by
  have nonneg (t : ℕ) (h : t ∈ range (F.d+1)) : 0 ≤ fee F a i t := by
    have := inc (show i+t < i+1+t by omega)
    exact mul_nonneg (coeff_nonneg p (Nat.le_of_lt_succ (mem_range.mp h))) (by omega)
  obtain ⟨j,h,e,n⟩ := unique_unit _ nonneg (by rw [fee_sum,eq]; omega)
  have l := Nat.le_of_lt_succ (mem_range.mp h)
  have w := coeff_nonneg p l
  have lo : 0 ≤ a (i+1+j)-a (i+j)-1 := by
    have := inc (show i+j < i+1+j by omega)
    omega
  unfold fee at e
  have b : coeff F j * 1 ≤ 1 := by
    refine le_trans ?_ e.le
    apply mul_le_mul_of_nonneg_left _ w
    by_contra! bad
    rw [show a (i+1+j)-a (i+j)-1 = 0 by omega,mul_zero] at e
    omega
  rw [mul_one] at b
  have c : coeff F j = 1 := by
    by_contra ne
    rw [show coeff F j = 0 by omega,zero_mul] at e
    omega
  rw [c,one_mul] at e
  refine ⟨j,l,c,by omega,?_⟩
  intro t ht nt pt
  have := (mul_eq_zero.mp (n t (mem_range.mpr (by omega)) nt)).resolve_left pt.ne'
  omega

end Greedy.Spacing

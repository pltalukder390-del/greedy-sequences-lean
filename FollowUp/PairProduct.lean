module

public import FollowUp.PairPolynomial

/-!
# The product formula and the first departure from simple doubling
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset

def level (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => level (smaller k) i

def multiplicity (k i : ℕ) := width (level k i) - width (level k (i+1))

variable {k n : ℕ} {A : Type*} [CommSemiring A]

theorem poly_step (k : ℕ) (a b : A) :
    poly k a b = (a+b)^(width k-width (smaller k)) * poly (smaller k) a (a+b) := by
  rcases lt_or_ge k 2 with pk|pk
  · rw [poly_base _ _ pk,poly_base _ _ (show smaller k < 2 by unfold smaller;omega),
      show width k=0 by unfold width;omega,Nat.zero_sub,pow_zero,one_mul]
  exact poly_rec a b pk

theorem poly_product (a b : A) (h : k ≤ n) :
    poly k a b = ∏ i ∈ range n, ((i+1) • a+b)^multiplicity k i := by
  induction n generalizing k b with
  | zero =>
    rw [poly_base a b (by omega),range_zero,prod_empty]
  | succ n ih =>
    have lt : smaller k ≤ n := by unfold smaller;omega
    rw [poly_step,ih (a+b) lt,prod_range_succ',mul_comm]
    congr 1
    · apply prod_congr rfl
      intro i _
      conv_rhs => rw [succ_nsmul,add_assoc]
      rfl
    simp [multiplicity,level]

theorem count (k : ℕ) :
    (models k).card = ∏ i ∈ range k, (i+2)^multiplicity k i := by
  rw [cardinal,poly_product (1:ℕ) 1 (le_refl k)]
  simp

def evaluate (k b : ℕ) : ℕ :=
  if k < 2 then 1 else (b+1)^(width k-width (smaller k)) * evaluate (smaller k) (b+1)
termination_by k
decreasing_by unfold smaller;omega

theorem evaluate_eq (k b : ℕ) : evaluate k b=poly k 1 b := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    rw [evaluate]
    split
    · rename_i h
      exact (poly_base _ _ h).symm
    rename_i h
    rw [ih (smaller k) (by unfold smaller;omega),poly_step k,add_comm (1:ℕ) b]

theorem executable (k : ℕ) : (models k).card=evaluate k 1 := by
  rw [evaluate_eq,cardinal]

theorem first_break :
    (models 16).card=128 ∧ (models 17).card=192 ∧ (models 18).card=384 := by
  simp only [executable]
  decide +kernel

end Greedy.Pairs

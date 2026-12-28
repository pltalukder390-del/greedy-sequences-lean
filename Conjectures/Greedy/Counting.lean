module

public import Conjectures.Greedy.Candidates

/-!
# Counting selected integers

For a strictly increasing positive integer sequence only the first
x indices can contribute. The Cauchy formulation is written with
cross-products: it tests the ratios A(x)/x with tolerances 1/K.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy

def countTerms (a : ℕ → ℤ) (x : ℤ) : ℤ :=
  ((range x.toNat).filter (fun i => a i ≤ x)).card

def DensityCauchy (a : ℕ → ℤ) : Prop :=
  ∀ K : ℤ, 0 < K → ∃ N : ℤ, ∀ x ≥ N, ∀ y ≥ N,
    K * |x * countTerms a y - y * countTerms a x| ≤ x*y

/-- Positive rational density with bounded discrepancy, a stronger property. -/
def RationalBound (a : ℕ → ℤ) : Prop :=
  ∃ p q D : ℤ, 0 < p ∧ 0 < q ∧ 0 ≤ D ∧
    ∀ x ≥ a 0, |q * countTerms a x - p*x| ≤ D

variable {F : Form} {a : ℕ → ℤ} {x : ℤ}

theorem count_in_gap (h : F.Run a) (i : ℕ) (lo : a i ≤ x) (hi : x < a (i+1)) :
    countTerms a x = (i:ℤ)+1 := by
  have eq : (range x.toNat).filter (fun t => a t ≤ x) = range (i+1) := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · intro hj
      exact h.inc.lt_iff_lt.mp (hj.2.trans_lt hi)
    intro hj
    have he := (h.inc.monotone (show j ≤ i by omega)).trans lo
    have := h.growth j
    exact ⟨by omega,he⟩
  simp [countTerms,eq]

theorem bracket (h : F.Run a) (hx : a 0 ≤ x) :
    ∃ i, a i ≤ x ∧ x < a (i+1) := by
  have hex : ∃ i, x < a i := by
    refine ⟨x.toNat,?_⟩
    have := h.growth x.toNat
    omega
  classical
  let j := Nat.find hex
  have hi : x < a j := Nat.find_spec hex
  have hj : 0 < j := h.inc.lt_iff_lt.mp (hx.trans_lt hi)
  refine ⟨j-1,le_of_not_gt (Nat.find_min hex (show j-1 < j by omega)),?_⟩
  rwa [Nat.sub_add_cancel hj]

theorem RationalBound.cauchy (h : F.Run a) (hb : RationalBound a) : DensityCauchy a := by
  obtain ⟨p,q,D,_,hq,hd,err⟩ := hb
  intro K hk
  refine ⟨max (a 0) (2*K*D),fun x hx y hy => ?_⟩
  obtain ⟨hx0,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hy0,hy'⟩ := max_le_iff.mp hy
  have xp := (h.first.trans_le hx0).le
  have yp := (h.first.trans_le hy0).le
  have le : |x*countTerms a y-y*countTerms a x| ≤ (x+y)*D := by
    calc
      _ ≤ q * |x*countTerms a y-y*countTerms a x| :=
        le_mul_of_one_le_left (abs_nonneg _) (by omega)
      _ = |x*(q*countTerms a y-p*y)-y*(q*countTerms a x-p*x)| := by
        rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
        congr 1
        ring
      _ ≤ |x*(q*countTerms a y-p*y)| + |y*(q*countTerms a x-p*x)| := abs_sub _ _
      _ ≤ (x+y)*D := by
        rw [abs_mul,abs_mul,abs_of_nonneg xp,abs_of_nonneg yp,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (err y hy0) xp)
          (mul_le_mul_of_nonneg_left (err x hx0) yp)
  refine (mul_le_mul_of_nonneg_left le hk.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hx' yp, mul_le_mul_of_nonneg_right hy' xp]

end Greedy

module

public import FollowUp.DefectSplit

/-!
# Local forcing from the absence of vacant windows
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def Deep (F : Form) (B : ℤ) : Prop :=
  ∃ h : ℕ, Bridge F h ∧ ((h:ℤ)+1)*F.slope ≤ B

def Dense (F : Form) (a : ℕ → ℤ) (x y : ℤ) : Prop :=
  ∀ t, x ≤ t → t+F.slope ≤ y → ∃ z, t ≤ z ∧ z < t+F.slope ∧ Output F a z

variable {F : Form} {a : ℕ → ℤ} {x y z B : ℤ} {k j : ℕ}

theorem dense_of_zero (zero : misses F a x y = 0) : Dense F a x y := by
  intro t l r
  by_contra bad
  have u : 0 < (vacant F a x y).card := card_pos.mpr ⟨t,vacant_iff.mpr ⟨l,r,bad⟩⟩
  unfold misses at zero
  omega

theorem Dense.step (dense : Dense F a x y) (p : Positive F) (inc : StrictMono a)
    (l : x ≤ F.value a k) (r : F.value a k+F.slope < y) :
    F.value a (k+1) = F.value a k+F.slope := by
  obtain ⟨v,lo,hi,j,e⟩ := dense (F.value a k+1) (by omega) (by omega)
  have s := p.large
  have t := Coincidence.stride p inc (i := k) (j := j)
  have index : j = k+1 := narrow_next p inc (by omega) (by omega)
  have := t (by omega)
  rw [← index]
  omega

theorem Dense.row (dense : Dense F a x y) (p : Positive F) (inc : StrictMono a)
    (lo : x ≤ F.value a k) (hi : F.value a k+j*F.slope < y) :
    F.value a (k+j) = F.value a k+j*F.slope := by
  induction j with
  | zero => simp
  | succ j ih =>
    have s := p.large
    have t : 0 ≤ (j:ℤ)*F.slope := mul_nonneg (by omega) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul] at hi ⊢
    have e := ih (by omega)
    rw [← Nat.add_assoc,dense.step p inc (k := k+j) (by omega) (by omega)]
    omega

theorem Dense.first (dense : Dense F a x y) (p : Positive F) (inc : StrictMono a)
    (len : Deep F (y-x)) :
    ∃ k, x ≤ F.value a k ∧ F.value a k < x+F.slope ∧ Class F (F.value a k) := by
  obtain ⟨h,b,e⟩ := len
  have s := p.large
  have v : 0 ≤ (h:ℤ)*F.slope := mul_nonneg (by omega) (by omega)
  rw [add_mul,one_mul] at e
  obtain ⟨_,l,r,k,rfl⟩ := dense x le_rfl (by omega)
  refine ⟨k,l,r,a k,?_⟩
  have q : ∀ j ≤ h, F.value a (k+j) = F.value a k+j*F.slope := by
    intro j hj
    have := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ h by omega) (show 0 ≤ F.slope by omega)
    exact dense.row p inc l (by omega)
  rw [value_on_run _ _ _ (bridged_run p inc b q)]
  omega

theorem Dense.mark (dense : Dense F a x y) (p : Positive F) (inc : StrictMono a)
    (len : Deep F (y-x)) (l : x ≤ z) (r : z < y) (cz : Class F z) : Output F a z := by
  obtain ⟨k,u,v,h⟩ := dense.first p inc len
  have s := p.large
  have d : F.slope ∣ z-F.value a k := by
    rw [← sub_sub_sub_cancel_right z _ (offset F)]
    exact dvd_sub cz h
  have lo : F.value a k ≤ z := by
    by_contra! bad
    have dv : F.slope ∣ F.value a k-z := by rw [← neg_sub]; exact dvd_neg.mpr d
    have := Int.le_of_dvd (sub_pos.mpr bad) dv
    omega
  obtain ⟨j,e⟩ := d
  have nj : 0 ≤ j := by
    by_contra! bad
    have := mul_neg_of_pos_of_neg (show 0 < F.slope by omega) bad
    omega
  have eq : F.value a k+j.toNat*F.slope = z := by
    rw [Int.toNat_of_nonneg nj,mul_comm]
    omega
  exact ⟨k+j.toNat,(dense.row p inc u (eq.trans_lt r)).trans eq⟩

end Greedy.Defect

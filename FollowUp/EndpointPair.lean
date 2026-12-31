module

public import FollowUp.EndpointWeighted

/-!
# Accounting for high members of a finite prefix
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section
open scoped Classical

def back (a : Stream) (j : ℕ) := Function.invFun a.val j - 1

def locate (a : Stream) (j : ℕ) := a.series 2 (back a j)

theorem back_read {a : Stream} {z j : ℕ} (hz : a.has z) (hj : a.has j) (lt : z < j) :
    a (back a j + 1) = j ∧ z ≤ a (back a j) ∧ a (back a j) < j := by
  obtain ⟨i,rfl⟩ := hz
  obtain ⟨k,rfl⟩ := hj
  have g := a.inc.lt_iff_lt.mp lt
  rw [back,Function.leftInverse_invFun a.inc.injective k,show k-1+1=k by omega]
  exact ⟨rfl,a.inc.monotone (by omega),a.inc (by omega)⟩

variable {a : Stream} {d : Sheet} {P : Plot} {b : Margin}

theorem high_charge (ok : Sound d b) (r : Rules d P) (hf : a.Free)
    {x : ℕ} (px : 72 ≤ x) :
    3300000000 * (mass a x 143 - 1/72) ≤
      2 * wh (realVal (d.g a)) 143 (2*143) := by
  classical
  let A := (Icc x 143).filter a.has
  let F := fun i : ℕ => 2 * (realVal (d.g a) i / i)
  have pos (i : ℕ) : 0 ≤ F i := by
    have h : 0 ≤ realVal (d.g a) i := by unfold realVal; exact_mod_cast g_nonneg ok r hf i
    unfold F
    positivity
  rw [mass,wh,mul_sum]
  change 3300000000 * ((∑ i ∈ A, (i:ℝ)⁻¹) - 1/72) ≤ ∑ i ∈ Ioc 143 (2*143), F i
  by_cases ne : A.Nonempty
  · let z := A.min' ne
    have hz : z ∈ A := A.min'_mem ne
    have l : 72 ≤ z := le_trans px (mem_Icc.mp (mem_filter.mp hz).1).1
    have info (j : ℕ) (hj : j ∈ A.erase z) :
        a (back a j+1) = j ∧ z ≤ a (back a j) ∧ a (back a j) < j ∧ j ≤ 143 := by
      obtain ⟨e,m⟩ := mem_erase.mp hj
      have lt : z < j := lt_of_le_of_ne (A.min'_le j m) e.symm
      obtain ⟨u,v,w⟩ := back_read (mem_filter.mp hz).2 (mem_filter.mp m).2 lt
      exact ⟨u,v,w,(mem_Icc.mp (mem_filter.mp m).1).2⟩
    have inj : Set.InjOn (locate a) (A.erase z) := by
      intro i hi j hj eq
      have e := (a.series 2).inc.injective eq
      exact (info i hi).1.symm.trans (by rw [e,(info j hj).1])
    have sub : (A.erase z).image (locate a) ⊆ Ioc 143 (2*143) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨u,v,w,g⟩ := info j hj
      rw [locate,a.pair,u,mem_Ioc]
      omega
    have single : (z:ℝ)⁻¹ ≤ 1/72 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast l)
    calc
      _ ≤ 3300000000 * (∑ j ∈ A.erase z, (j:ℝ)⁻¹) := by
        rw [← sum_erase_add _ _ hz]
        linarith only [single]
      _ ≤ ∑ i ∈ (A.erase z).image (locate a), F i := by
        rw [sum_image inj,mul_sum]
        apply sum_le_sum
        intro j hj
        obtain ⟨u,v,w,g⟩ := info j hj
        have pj : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        have small : (locate a j:ℝ) ≤ 2*j := by
          exact_mod_cast (show locate a j ≤ 2*j by rw [locate,a.pair,u]; omega)
        have ps : (0:ℝ) < locate a j := by exact_mod_cast (a.series 2).pos (back a j)
        have h := pair_mark ok r hf (locate a j)
        have e : (a.series 2).has (locate a j) := ⟨_,rfl⟩
        rw [hit,ite_eq_left e,mul_one] at h
        have low : 3300000000 ≤ realVal (d.g a) (locate a j) := by
          unfold realVal; exact_mod_cast h
        unfold F
        rw [← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ pj ps]
        linarith only [small,mul_le_mul_of_nonneg_right low pj.le]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact le_trans (by norm_num : (3300000000:ℝ) * (0-1/72) ≤ 0)
      (sum_nonneg fun i _ => pos i)

end

end Greedy.Harmonic.EndPoint

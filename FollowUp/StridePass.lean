module

public import FollowUp.StrideCompact
public import FollowUp.OrderGrid

/-!
# Equivalence of finite tests and the positive polynomial condition
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {Q : Form} {s N T A : ℕ} {t : ℝ}

theorem mono_poly (f : Focus Q s N) {x y : ℝ} (hx : 0≤x) (le : x≤y) (T : ℕ) :
    poly Q s T x ≤ poly Q s T y := by
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx le _)
    (by exact_mod_cast f.fee_nonneg j)

theorem mesh_pos (f : Focus Q s N) (c : Certificate Q s N T A)
    (ht : 0≤t) (hu : t≤1) : 0<reduced Q s N T t := by
  have ar : (0:ℝ)<A := by exact_mod_cast c.pos
  have nr : (0:ℝ)<N := by exact_mod_cast f.gain
  obtain ⟨j,hj,l,u⟩ := cover c.pos ht hu
  suffices h : ∃ q : ℕ, q≤A ∧ (q:ℝ)/A≤t ∧ t<((q:ℝ)+1)/A by
    obtain ⟨q,hq,lo,hi⟩ := h
    have v := mono_poly f (by positivity) lo T
    rw [reduced]
    linarith [c.bound q hq,mul_lt_mul_of_pos_left hi nr]
  rcases lt_or_eq_of_le u with h|h
  · exact ⟨j,hj.le,l,h⟩
  refine ⟨j+1,by omega,?_,?_⟩
  · rw [Nat.cast_succ,h]
  rw [h,Nat.cast_succ]
  exact div_lt_div_of_pos_right (by linarith) ar

theorem pass_of_certificate (f : Focus Q s N) (c : Certificate Q s N T A) :
    Pass Q s N := by
  intro t ht hu
  have pos := mesh_pos f c ht hu
  have mono : poly Q s T t≤poly Q s (Q.d+T) t := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro j _ _
    exact mul_nonneg (by exact_mod_cast f.fee_nonneg j) (pow_nonneg ht _)
  rw [tails f (show Q.d≤Q.d+T by omega)]
  have e : 0<reduced Q s N (Q.d+T) t := by unfold reduced at *; linarith
  rcases lt_or_eq_of_le hu with lo|rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lo) e) (pow_nonneg ht _)
  simp

theorem equivalent (f : Focus Q s N) (z : 0<Q.last) :
    Pass Q s N ↔ ∃ T A, Certificate Q s N T A :=
  ⟨certificate_of_pass f z,fun ⟨_,_,c⟩ => pass_of_certificate f c⟩

end Greedy.Mixed.Stride

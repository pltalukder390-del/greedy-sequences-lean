module

public import FollowUp.DriftLaw

/-!
# Estimates at arbitrary endpoints near powers of a base
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

namespace Law

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}
variable (h : Law s p q C D)
include h

theorem near (m u y K : ℕ) (lo : s^m*u≤y) (hi : y≤s^m*(u+K)) :
    |q^m*D y-p^m*D u| ≤ p^m*((K:ℤ)*C)+(p^m-q^m)*error s q C := by
  induction m generalizing y with
  | zero =>
    simp only [pow_zero,one_mul] at lo hi
    simp only [pow_zero,one_mul,sub_self,zero_mul,add_zero]
    exact (h.lipschitz lo).trans (mul_le_mul_of_nonneg_right (by omega) h.pos.le)
  | succ m ih =>
    have sp : 0<s := by have := h.base; omega
    rw [pow_succ',mul_assoc] at lo hi
    have a : s^m*u≤y/s := (Nat.le_div_iff_mul_le sp).mpr (by rwa [mul_comm])
    have b := Nat.div_le_div_right hi (c:=s)
    rw [Nat.mul_div_cancel_left _ sp] at b
    have v := ih (y/s) a b
    let E := error s q C
    have le : q^m*E ≤ (p-q)*q^m*E := by
      have more := mul_le_mul_of_nonneg_right (show 1≤p-q by have := h.expand; omega)
        (pow_nonneg h.qpos.le m)
      exact mul_le_mul_of_nonneg_right (by linarith) h.epos.le
    calc
      _ = |q^m*(q*D y-p*D (y/s)) + p*(q^m*D (y/s)-p^m*D u)| := by
        rw [pow_succ,pow_succ]
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ q^m*E+p*(p^m*((K:ℤ)*C)+(p^m-q^m)*E) := by
        rw [abs_mul,abs_mul,abs_of_pos (pow_pos h.qpos m),abs_of_pos h.ppos]
        exact add_le_add (mul_le_mul_of_nonneg_left (h.rounded y) (pow_nonneg h.qpos.le m))
          (mul_le_mul_of_nonneg_left v h.ppos.le)
      _ ≤ _ := by
        rw [pow_succ,pow_succ]
        unfold E at le ⊢
        linarith only [le]

theorem exact_scale (m u : ℕ) :
    |q^m*D (s^m*u)-p^m*D u| ≤ (p^m-q^m)*error s q C := by
  simpa using h.near m u (s^m*u) 0 le_rfl (by simp)

theorem coarse (m u y K : ℕ) (lo : s^m*u≤y) (hi : y≤s^m*(u+K)) :
    |q^m*D y-p^m*D u| ≤ p^m*((K:ℤ)*C+error s q C) := by
  apply (h.near m u y K lo hi).trans
  have e := mul_nonneg (pow_nonneg h.qpos.le m) h.epos.le
  linarith only [e]

/-- The positive gap p-q is absorbed by measuring a difference over a
dilation. This will be used for both cases of the proof. -/
theorem control (m u : ℕ) (hm : 0<m) :
    |D u| ≤ q^m*|D (s^m*u)-D u|+(p^m-q^m)*error s q C := by
  have gt : q^m < p^m := pow_lt_pow_left₀ h.expand h.qpos.le hm.ne'
  calc
    _ ≤ (p^m-q^m)*|D u| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    _ = |q^m*(D (s^m*u)-D u) - (q^m*D (s^m*u)-p^m*D u)| := by
      rw [← abs_of_pos (sub_pos.mpr gt),← abs_mul]
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul,abs_of_pos (pow_pos h.qpos m)]) (h.exact_scale m u))

end Law

end Greedy.Drift

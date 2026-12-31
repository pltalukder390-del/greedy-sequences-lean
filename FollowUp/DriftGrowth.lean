module

public import FollowUp.DriftScale

/-!
# Unboundedness at multiples and across dilations
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

theorem sum_block (D : ℕ → ℤ) (t k x : ℕ) :
    (∑ i ∈ range k, block D (t+i) x)=D ((t+k)*x)-D (t*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,block,← Nat.add_assoc]
    omega

namespace Law
variable (h : Law s p q C D)
include h
variable (u : Unbounded D)
include u

theorem at_multiples {t : ℕ} (ht : 0<t) (M : ℤ) :
    ∃ x, M < |D (t*x)| := by
  obtain ⟨n,b⟩ := u (M+t*C)
  refine ⟨n/t,?_⟩
  have low := Nat.mul_div_le n t
  have le : (n:ℤ)-↑(t*(n/t):ℕ)≤t := by
    have := Nat.mod_lt n ht
    rw [Nat.mod_eq_sub_mul_div] at this
    omega
  have near := (h.lipschitz low).trans (mul_le_mul_of_nonneg_right le h.pos.le)
  have z := abs_sub_le (D n) (D (t*(n/t))) 0
  rw [sub_zero,sub_zero] at z
  omega

theorem scaled_unbounded {t : ℕ} (ht : 0<t) {m : ℕ} (hm : 0<m) (M : ℤ) :
    ∃ x, M < |D (s^m*(t*x))-D (t*x)| := by
  obtain ⟨x,e⟩ := h.at_multiples u ht (q^m*M+(p^m-q^m)*error s q C)
  refine ⟨x,?_⟩
  have := h.control m (t*x) hm
  exact lt_of_mul_lt_mul_left (show q^m*M < q^m*|D (s^m*(t*x))-D (t*x)| by omega)
    (pow_nonneg h.qpos.le m)

theorem no_repeat {n m : ℕ} (lt : n<m) :
    ¬∀ x, D (s^n*x)=D (s^m*x) := by
  intro e
  have pos := h.base
  obtain ⟨x,ne⟩ := h.scaled_unbounded u (show 0<s^n by positivity)
    (show 0<m-n by omega) 0
  rw [← mul_assoc,pow_sub_mul_pow _ lt.le,← e,sub_self,abs_zero] at ne
  exact lt_irrefl _ ne

theorem unbounded_block {T : ℕ} (ht : 0<T) :
    ∃ t, T≤t ∧ ∀ M : ℤ, ∃ x, M < |block D t x| := by
  by_contra! closed
  have all (k : ℕ) : ∃ B : ℤ, ∀ x, |D ((T+k)*x)-D (T*x)|≤B := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨B,hB⟩ := closed (T+k) (by omega)
      refine ⟨B+A,fun x => ?_⟩
      rw [← Nat.add_assoc]
      exact (abs_sub_le _ (D ((T+k)*x)) _).trans (add_le_add (hB x) (hA x))
  obtain ⟨B,w⟩ := all (s*T-T)
  have base := h.base
  have lo : T≤s*T := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨x,e⟩ := h.scaled_unbounded u ht (show 0<1 by decide) B
  rw [pow_one,← mul_assoc] at e
  exact (not_lt_of_ge (by simpa [Nat.add_sub_of_le lo] using w x)) e

end Law

end Greedy.Drift

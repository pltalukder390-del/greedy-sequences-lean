module

public import FollowUp.DriftScale

/-!
# Sublinearity with integer tolerances
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

/-- For every requested slope 1/K there is an additive constant. -/
def Sublinear (D : ℕ → ℤ) : Prop :=
  ∀ K : ℤ, 0<K → ∃ B : ℤ, 0≤B ∧ ∀ n : ℕ, K*|D n|≤n+B

theorem spread {p t : ℤ} (hp : 0<p) (ht : p<t) (m : ℕ) :
    (p+m)*p^m≤p*t^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have e := mul_le_mul_of_nonneg_right ih (show 0≤t by omega)
    have a := mul_le_mul_of_nonneg_left (show p+1≤t by omega)
      (show 0≤(p+(m:ℤ))*p^m by positivity)
    have b := mul_nonneg (Int.natCast_nonneg m) (pow_nonneg hp.le m)
    linarith only [a,b,e]

namespace Law
variable (h : Law s p q C D)
include h

theorem beat (K : ℤ) : ∃ m : ℕ, K*C*p^m≤q^m*(s:ℤ)^m := by
  let m := (p*K*C).toNat
  have lb : p*K*C≤p+m := by have := h.ppos; unfold m; omega
  have u := mul_le_mul_of_nonneg_right lb (pow_nonneg h.ppos.le m)
  have w := spread h.ppos h.slow m
  rw [mul_pow] at w
  refine ⟨m,?_⟩
  exact le_of_mul_le_mul_left (by linarith only [u,w]) h.ppos

theorem sublinear : Sublinear D := by
  intro K hk
  obtain ⟨m,small⟩ := h.beat K
  let B := K*p^m*(C+error s q C)
  have lp := h.ppos
  have lc := h.pos
  have le := h.epos
  have nn : 0≤B := by unfold B; positivity
  refine ⟨B,nn,?_⟩
  intro n
  let u := n/s^m
  have sp := h.base
  have lo : s^m*u≤n := Nat.mul_div_le n _
  have hi : n≤s^m*(u+1) := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0<s^m)).mp
      (show n/s^m<u+1 by unfold u; omega)).le
  have avg := h.coarse m u n 1 lo hi
  have e : q^m*|D n|≤p^m*((u:ℤ)*C)+p^m*(C+error s q C) := by
    have t := abs_sub_le (q^m*D n) (p^m*D u) 0
    rw [sub_zero,sub_zero,abs_mul,abs_mul,abs_of_pos (pow_pos h.qpos m),
      abs_of_pos (pow_pos h.ppos m)] at t
    rw [Nat.cast_one,one_mul] at avg
    linarith only [t,avg,mul_le_mul_of_nonneg_left (h.origin u) (pow_nonneg h.ppos.le m)]
  have f : (s:ℤ)^m*(u:ℤ)≤n := by exact_mod_cast lo
  have qb := le_mul_of_one_le_left nn
    (show 1≤q^m by have := pow_pos h.qpos m; omega)
  apply le_of_mul_le_mul_left _ (pow_pos h.qpos m)
  unfold B at *
  linarith only [mul_le_mul_of_nonneg_left e hk.le,
    mul_le_mul_of_nonneg_right small (Int.natCast_nonneg u),
    mul_le_mul_of_nonneg_left f (pow_nonneg h.qpos.le m),qb]

end Law

end Greedy.Drift

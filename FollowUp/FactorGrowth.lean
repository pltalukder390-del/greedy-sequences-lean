module

public import FollowUp.FactorCount

/-!
# Superlinear growth at all sufficiently large lengths

The equal-level bound works without coprimality. When the multipliers
are coprime, the two levels can be chosen separately to improve the
power in the lower bound.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Factors

variable {p q d R Q k l n : ℕ} {a : ℕ → ℤ}

theorem double_scale (p k : ℕ) : 2*scale p k=(4*p)^(k+1) := by
  rw [scale,unitAt,mul_pow]
  ring

theorem scale_compare (pq : p ≤ q) (k : ℕ) : scale p k ≤ scale q k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq _)

theorem bracket (op : Odd p) (lo : 18*scale p k ≤ n) :
    ∃ j, k ≤ j ∧ 18*scale p j ≤ n ∧ n < 72*p*scale p j := by
  have pp := op.pos
  have exists_big : ∃ t, n < 18*scale p t := by
    have u : n+1 < (4*p)^(n+1) := Nat.lt_pow_self (by omega)
    rw [← double_scale] at u
    exact ⟨n,by omega⟩
  let t := Nat.find exists_big
  have hi : n < 18*scale p t := Nat.find_spec exists_big
  have kt : k < t := by
    by_contra bad
    have := scale_mono op (show t ≤ k by omega)
    omega
  have prev : ¬ n < 18*scale p (t-1) := Nat.find_min exists_big (show t-1<t by omega)
  refine ⟨t-1,by omega,by omega,lt_of_lt_of_eq hi ?_⟩
  conv => lhs; rw [show t = t-1+1 by omega,scale_step]
  ring

theorem level_lcm (ep : p=d*R) (eq : q=d*Q) (co : R.Coprime Q) (k : ℕ) :
    (scale p k).lcm (scale q k) = scale q k*R^(k+1) := by
  rw [scale, scale, Nat.lcm_mul_left,ep,eq,mul_pow,mul_pow,Nat.lcm_mul_left,
    Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr ((co.pow _ _).gcd_eq_one)))]
  ring

theorem Pair.same_level (h : Pair p q a) (hp : ¬ p ∣ q) (hq : ¬ q ∣ p) (pq : p ≤ q)
    (len : 18*scale q k ≤ n) :
    scale q k*(p/(p.gcd q))^(k+1) ≤ count (points a) n := by
  have ep := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have eq := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have co := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q h.left.pos)
  rw [← level_lcm ep eq co k]
  exact h.factor_bound hp hq (le_trans (Nat.mul_le_mul_left _ (scale_compare pq _)) len) len

theorem Pair.superlinear_ordered (h : Pair p q a) (hp : ¬ p ∣ q) (hq : ¬ q ∣ p) (pq : p ≤ q)
    (K : ℕ) : ∃ n₀, ∀ n ≥ n₀, K*n < count (points a) n := by
  have large : 1 < p/(p.gcd q) := by
    have e := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
    have pos := h.left.pos
    have u := Nat.gcd_dvd_right p q
    generalize p/(p.gcd q) = z at *
    by_contra bad
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
    · rw [mul_zero] at e
      omega
    rw [mul_one] at e
    exact hp (e ▸ u)
  refine ⟨18*scale q (K*(72*q)),?_⟩
  intro n hn
  obtain ⟨j,ge,lo,hi⟩ := bracket h.right hn
  have peak : j+1 < (p/(p.gcd q))^(j+1) := Nat.lt_pow_self large
  apply lt_of_lt_of_le _ (h.same_level hp hq pq lo)
  have key := Nat.mul_lt_mul_of_pos_left
    (show K*(72*q) < (p/(p.gcd q))^(j+1) by omega) (scale_pos h.right j)
  calc
    K*n ≤ K*(72*q*scale q j) := Nat.mul_le_mul_left K hi.le
    _ = scale q j*(K*(72*q)) := by ring
    _ < _ := key

theorem Pair.superlinear (h : Pair p q a) (hp : ¬ p ∣ q) (hq : ¬ q ∣ p)
    (K : ℕ) : ∃ n₀, ∀ n ≥ n₀, K*n < count (fun x => Occurs a x) n := by
  rcases le_total p q with u|u
  · exact h.superlinear_ordered hp hq u K
  exact h.swap.superlinear_ordered hq hp u K

theorem Pair.two_levels (h : Pair p q a) (hp : 1 < p) (hq : 1 < q) (co : p.Coprime q)
    (lenp : 18*scale p k ≤ n) (lenq : 18*scale q l ≤ n) :
    scale p k*q^(l+1) ≤ count (points a) n := by
  have ndp : ¬ p ∣ q := fun d => (ne_of_gt hp) (co.eq_one_of_dvd d)
  have ndq : ¬ q ∣ p := fun d => (ne_of_gt hq) (co.symm.eq_one_of_dvd d)
  have c : (scale p k).Coprime (q^(l+1)) :=
    (((Nat.coprime_two_left.mpr h.right).mul_left
      ((four_coprime h.right).symm.pow_left k)).mul_left (co.pow_left _)).pow_right _
  have d := c.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ (scale q l))
    (dvd_trans (dvd_mul_left _ (unitAt l)) (Nat.dvd_lcm_right _ _))
  exact le_trans (Nat.le_of_dvd (Nat.lcm_pos (scale_pos h.left k) (scale_pos h.right l)) d)
    (h.factor_bound ndp ndq lenp lenq)

end Greedy.TwoScales

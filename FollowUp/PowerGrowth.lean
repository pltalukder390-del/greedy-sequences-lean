module

public import FollowUp.FactorGrowth

/-!
# Rational exponents, including a family tending to two

Using only integer powers, a comparison (4q)^u ≤ q^v gives exponent
1 + u/v for the factor count. Take p=3 and q=4^u+1 to attain every
lower exponent 2-1/(u+1) with u positive.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Factors

variable {p q n u v : ℕ} {a : ℕ → ℤ}

theorem scale_power {l : ℕ} (hi : n < 72*q*scale q l) (exp : (4*q)^u ≤ q^v) :
    n^u ≤ (36*q)^u * (q^(l+1))^v := by
  have e : 72*q*scale q l = 36*q*(4*q)^(l+1) := by rw [← double_scale]; ring
  rw [e] at hi
  apply le_trans (Nat.pow_le_pow_left hi.le u)
  rw [mul_pow,← pow_mul,mul_comm (l+1) u,pow_mul,← pow_mul q (l+1) v,mul_comm (l+1) v,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left exp _)

theorem Pair.power_bound (h : Pair p q a) (hp : 1 < p) (hq : 1 < q) (co : p.Coprime q)
    (exp : (4*q)^u ≤ q^v) (lenp : 36*p ≤ n) (lenq : 36*q ≤ n) :
    n^(v+u) ≤ (72*p)^v*(36*q)^u*(count (fun x => Occurs a x) n)^v := by
  have start (r : ℕ) : 18*scale r 0 = 36*r := by rw [scale,unitAt]; ring
  obtain ⟨k,_,l₁,u₁⟩ := bracket h.left (show 18*scale p 0 ≤ n by rwa [start])
  obtain ⟨l,_,l₂,u₂⟩ := bracket h.right (show 18*scale q 0 ≤ n by rwa [start])
  have two := h.two_levels hp hq co l₁ l₂
  rw [pow_add]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left u₁.le v) (scale_power u₂ exp))
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two v))
  rw [mul_pow,mul_pow (scale p k)]
  exact le_of_eq (by ring)

def parameter (u : ℕ) := 4^u+1

theorem param_odd (hu : 0 < u) : Odd (parameter u) := by
  have d := pow_dvd_pow 4 (show 1 ≤ u from hu)
  rw [pow_one] at d
  rw [parameter,Nat.odd_iff]
  omega

theorem param_coprime (u : ℕ) : Nat.Coprime 3 (parameter u) := by
  have e : parameter u % 3 = 2 := by
    rw [parameter,Nat.add_mod,Nat.pow_mod,show 4%3=1 by decide,one_pow]
    decide
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,e]
  decide

theorem near_quadratic (hu : 0 < u) :
    let q := parameter u
    (∃! a, Pair 3 q a) ∧ ∀ a, Pair 3 q a → ∀ n ≥ 36*q,
      n^(2*u+1) ≤ 216^(u+1)*(36*q)^u*(count (fun x => Occurs a x) n)^(u+1) := by
  dsimp only
  have oq := param_odd hu
  obtain ⟨a,h⟩ := exists_pair (show Odd 3 by decide) oq
  refine ⟨⟨a,h,fun _ h' => h'.unique h⟩,?_⟩
  intro b g n len
  have low := Nat.pow_le_pow_right (show 0 < (4:ℕ) by decide) (show 1 ≤ u from hu)
  rw [pow_one] at low
  have big : 4 < parameter u := by unfold parameter; omega
  have e : (4*parameter u)^u ≤ (parameter u)^(u+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ (by unfold parameter; omega)
  rw [show 2*u+1=u+1+u by omega]
  exact g.power_bound (by decide) (by omega) (param_coprime u) e (by omega) len

end Greedy.TwoScales

module

public import FollowUp.MixedBound

/-!
# An explicit logarithmic choice for the packing parameter
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

variable {F Q : Form} {p d b : ℕ} {H G : ℤ}

theorem bernoulli (p : ℤ) (hp : 0<p) (l : ℕ) :
    (p+l)*p^l ≤ p*(p+1)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have v := mul_le_mul_of_nonneg_right ih (show 0≤p+1 by omega)
    have t : 0≤(l:ℤ)*p^l := by positivity
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith

theorem double (hp : 0<p) : 2*(p:ℤ)^p ≤ (p+1:ℤ)^p := by
  have u := bernoulli p (by omega) p
  apply le_of_mul_le_mul_left _ (show 0<(p:ℤ) by omega)
  linarith

theorem multiple (hp : 0<p) (b : ℕ) :
    2^b*(p:ℤ)^(p*b) ≤ (p+1:ℤ)^(p*b) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (double hp) _

theorem admissible (hp : 0<p) (hb : 2*p*d<2^b)
    (hh : 0<H) (size : G≤2*H) :
    (p:ℤ)^(p*b) * (p*(d*G)) < (p+1:ℤ)^(p*b)*H := by
  have e : 2*(p:ℤ)*d<2^b := by exact_mod_cast hb
  have k := mul_lt_mul_of_pos_right e hh
  have t := mul_le_mul_of_nonneg_left size (show 0≤(p:ℤ)*d by positivity)
  have q : (p:ℤ)*(d*G)<2^b*H := by linarith
  calc
    _ < (p:ℤ)^(p*b)*(2^b*H) := mul_lt_mul_of_pos_left q (by positivity)
    _ = 2^b*(p:ℤ)^(p*b)*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (multiple hp b) hh.le

/-- For any b with 2^b>2pd, all gaps are at most 4(dpb+1)-1. -/
theorem outward_log (fp : Positive F) (q : Outward Q) (hp : 0<p)
    (low : ∀ j<Q.d, -(p:ℤ)≤pref Q j) (hb : 2*p*Q.d<2^b) :
    (∃! a, Run F Q a) ∧ ∀ a, Run F Q a → ∀ n,
      diff a n≤4*(↑(Q.d*(p*b))+1)-1 := by
  let H : ℤ := 2*(↑(Q.d*(p*b))+1)
  have hh : 0<H := by unfold H; omega
  refine outward_pair fp q (by omega : 0<(p:ℤ)) low (admissible hp hb hh ?_) hh ?_
  · unfold H
    omega
  unfold H
  omega

end Greedy.Mixed

module

public import FollowUp.UpperIterate
public import FollowUp.RateTheorem

/-!
# Ordinary density bounds and the limiting finite optimum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

open Filter Topology Rates

theorem square_le_pow (n : ℕ) : (n+1)^2 ≤ 4096^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 4096 ih)
    nlinarith [Nat.zero_le n]

theorem logarithmic_loss {m N : ℕ} (h : 4096^m ≤ N) :
    m*(Nat.log 4096 (N+1)+1) ≤ N+1 := by
  have k := Nat.le_log_of_pow_le (by decide : 1 < 4096) (h.trans (Nat.le_succ _))
  apply (Nat.mul_le_mul_right _ (k.trans (Nat.le_succ _))).trans
  rw [← sq]
  exact (square_le_pow _).trans (Nat.pow_log_le_self _ (by omega))

theorem ratio_bound (cert : Tests) {A : Finset ℕ} {N m : ℕ} (sub : A ⊆ Icc 1 N)
    (free : Free A) (hn : 4096^m ≤ N) :
    2430*m*A.card ≤ 1589*m*N + 948317*N := by
  have x := Nat.mul_le_mul_left m (finite cert sub free)
  have y := logarithmic_loss hn
  have pm : 0 < 4096^m := Nat.pow_pos (by decide)
  have small : m ≤ N := le_trans (by
    have v := square_le_pow m
    nlinarith [Nat.zero_le m] : m ≤ 4096^m) hn
  linarith only [x,y,small,pm,hn]

/-- For every strictly larger slope there is an explicit finite threshold.
No existence hypothesis on the density of an infinite sequence is needed. -/
theorem eventual_upper (cert : Tests) {r : ℝ} (hr : 1589/2430 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, Free A → (A.card : ℝ)/N < r := by
  have p : 0 < 2430*r-1589 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (948317/(2430*r-1589))
  have pm : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have big := (div_lt_iff₀ p).mp hm
  apply (eventually_ge_atTop (4096^m : ℕ)).mono
  intro N hn A sub good
  have pn : (0:ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 4096)) hn
  have z : (2430:ℝ)*m*A.card ≤ 1589*m*N + 948317*N := by
    exact_mod_cast ratio_bound cert sub good hn
  rw [div_lt_iff₀ pn]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2430:ℝ)*m by positivity)
  linarith only [z,mul_lt_mul_of_pos_right big pn]

theorem limit_upper (cert : Tests) {l : ℝ} (hl : Tendsto density atTop (𝓝 l)) :
    l ≤ 1589/2430 := by
  by_contra! b
  obtain ⟨r,p,q⟩ := exists_between b
  have le : l ≤ r := by
    apply le_of_tendsto hl
    apply (eventual_upper cert p).mono
    intro N h
    obtain ⟨A,sub,f,e⟩ := maximizer N
    rw [density,e]
    exact (h A sub (of_all f)).le
  exact q.not_ge le

theorem interval (cert : Tests) :
    ∃ l : ℝ, 3452551513/6270566400 ≤ l ∧ l ≤ 1589/2430 ∧
      Tendsto density atTop (𝓝 l) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ N, 2^(100*n^3*2^n) ≤ N → |density N - l| ≤ 15/2^n := by
  obtain ⟨l,h,a⟩ := approximations
  exact ⟨l,limit_lower h,limit_upper cert h,h,a⟩

theorem gain : (13865:ℝ)/21168 - 1589/2430 = 1037/952560 := by norm_num

end Greedy.Upper

module

public import FollowUp.RateDivisors

/-!
# A weighted distance on exponent vectors
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def offset (a b : ℕ) := a-b+(b-a)

def energy (K Q g : ℕ) := ∑ p ∈ smallPrimes K, p * offset (g.factorization p) (Q.factorization p)

theorem energy_le {g Q : ℕ} (hq : 0 < Q) (hg : g ∈ divBox Q) (K : ℕ) :
    energy K Q g ≤ Q := by
  apply le_trans _ (prime_cost Q (smallPrimes K))
  apply sum_le_sum
  intro p hp
  apply Nat.mul_le_mul_left
  have u := (divBox_iff hq (divBox_bounds hg).1).mp hg p (mem_smallPrimes.mp hp).1
  unfold offset
  omega

theorem energy_mul {k g : ℕ} (hk : 0 < k) (hg : 0 < g) (K Q : ℕ) :
    energy K Q (k*g) ≤ energy K Q g + k ∧ energy K Q g ≤ energy K Q (k*g) + k := by
  have near := prime_cost k (smallPrimes K)
  unfold energy
  rw [Nat.factorization_mul hk.ne' hg.ne']
  constructor
  · apply le_trans _ (Nat.add_le_add_left near _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← Nat.mul_add, add_apply]
    apply Nat.mul_le_mul_left
    unfold offset
    omega
  · apply le_trans _ (Nat.add_le_add_left near _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← Nat.mul_add, add_apply]
    apply Nat.mul_le_mul_left
    unfold offset
    omega

theorem reflect_energy {g Q : ℕ} (hq : 0 < Q) (hg : g ∈ divBox Q) (K : ℕ) :
    energy K Q (Q^2/g) = energy K Q g := by
  have u := (divBox_iff hq (divBox_bounds hg).1).mp hg
  unfold energy
  rw [Nat.factorization_div ((mem_divBox hq).mp hg), Nat.factorization_pow]
  apply sum_congr rfl
  intro p hp
  rw [Finsupp.tsub_apply, smul_apply, smul_eq_mul]
  have hu := u p (mem_smallPrimes.mp hp).1
  congr 1
  unfold offset
  omega

theorem shift_energy {p g t K Q : ℕ} (hp : p ∈ smallPrimes K) (hq : 0 < Q)
    (hg : g ∈ divBox Q) (ht : g.factorization p + t ≤ Q.factorization p) :
    g*p^t ∈ divBox Q ∧ energy K Q g = energy K Q (g*p^t) + p*t := by
  have pp := (mem_smallPrimes.mp hp).1
  have pg := (divBox_bounds hg).1
  have pf : ∀ q, (g*p^t).factorization q = g.factorization q + if q = p then t else 0 := by
    intro q
    rw [Nat.factorization_mul pg.ne' (Nat.pow_pos pp.pos).ne', pp.factorization_pow,
      add_apply, Finsupp.single_apply]
  constructor
  · apply (divBox_iff hq (Nat.mul_pos pg (Nat.pow_pos pp.pos))).mpr
    intro q pq
    rw [pf q]
    by_cases h : q = p
    · subst q
      simp only [ite_true]
      omega
    · rw [ite_eq_right h, Nat.add_zero]
      exact (divBox_iff hq pg).mp hg q pq
  · unfold energy
    rw [← add_sum_erase _ _ hp, ← add_sum_erase _ (fun q => q * offset
      ((g*p^t).factorization q) (Q.factorization q)) hp]
    have he : (∑ q ∈ (smallPrimes K).erase p,
        q * offset ((g*p^t).factorization q) (Q.factorization q)) =
        ∑ q ∈ (smallPrimes K).erase p, q * offset (g.factorization q) (Q.factorization q) := by
      apply sum_congr rfl
      intro q hq'
      simp only [pf q, (mem_erase.mp hq').1, ite_false, Nat.add_zero]
    rw [he, pf p, ite_eq_left rfl, Nat.add_right_comm _ _ (p*t), ← Nat.mul_add]
    congr 2
    unfold offset
    omega

end Greedy.Rates

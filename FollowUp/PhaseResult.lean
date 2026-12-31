module

public import FollowUp.PhaseOrder
public import FollowUp.PhaseRay

/-!
# Exact dilation errors, and the positive order at every threshold
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem pointwise (m : ℕ) (lo : 8*(10*L)^m≤n+5) (hi : n+5≤8*(10*L)^(m+1)) :
    3^m*(70*(L:ℤ)-30)≤2^m*disc L a n ∧
    2^m*(disc L a n+500*(L:ℤ)+15)≤3^m*(1260*(L:ℤ)) := by
  have := one_le_pow₀ (show 1≤10*L by omega) (n:=m)
  exact ⟨floor_count r m lo,ceiling_count r m (by omega) hi⟩

omit r in
theorem scale_at (h : 5≤L) (p : 3≤n) : ∃ m : ℕ, 8*(10*L)^m≤n+5 ∧ n+5<8*(10*L)^(m+1) := by
  classical
  have ex : ∃ k : ℕ, n+5<8*(10*L)^k := by
    have u := Nat.lt_two_pow_self (n:=n+5)
    have v := Nat.pow_le_pow_left (show 2≤10*L by omega) (n+5)
    exact ⟨n+5,by omega⟩
  have t := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero => rw [eq,pow_zero] at t; omega
  | succ m =>
    have := Nat.find_min ex (show m<Nat.find ex by omega)
    rw [eq] at t
    exact ⟨m,by omega,t⟩

theorem best_coefficient {c : ℤ} :
    (∀ m n : ℕ, 8*(10*L)^m≤n+5 → n+5≤8*(10*L)^(m+1) →
      3^m*c≤2^m*disc L a n) ↔ c≤70*(L:ℤ)-30 := by
  constructor
  · intro q
    have p := q 0 (15*L+1) (by simp; omega) (by simp; omega)
    rw [pow_zero,pow_zero,one_mul,one_mul,
      ((tail_minimum r (n:=15*L+1) (by omega)).2.mpr rfl)] at p
    exact p
  intro v m n l u
  exact (mul_le_mul_of_nonneg_left v (by positivity)).trans (pointwise r m l u).1

omit r in
theorem main (h : 5≤L) :
    ∃! a, Run (P L h) Q a ∧
      (∀ i n : ℕ, a i<n → (n:ℤ)≤a (i+1) → remainder L a n=rule L i (mid a i n)) ∧
      (∀ z : ℤ, possible L z ↔ ∀ N : ℕ, ∃ n, N≤n ∧ n<N+200*L ∧ remainder L a n=z) ∧
      (∀ n : ℕ, 2≤n → 0<disc L a n) ∧
      (∀ n : ℕ, 3≤n → 70*(L:ℤ)-30≤disc L a n ∧
        (disc L a n=70*(L:ℤ)-30 ↔ n=15*L+1)) ∧
      (∀ m n : ℕ, 8*(10*L)^m≤n+5 → n+5≤8*(10*L)^(m+1) →
        3^m*(70*(L:ℤ)-30)≤2^m*disc L a n ∧
        2^m*(disc L a n+500*(L:ℤ)+15)≤3^m*(1260*(L:ℤ))) := by
  obtain ⟨a,q,uniq⟩ := exists_unique h
  refine ⟨a,⟨q,fun _ _ x y => exact_remainder q x y,?_,fun _ v => positive q v,
    fun _ p => tail_minimum q p,fun m _ lo hi => pointwise q m lo hi⟩,
    fun b hb => uniq b hb.1⟩
  intro z
  refine ⟨fun p => returns q p,?_⟩
  intro u
  obtain ⟨n,_,_,e⟩ := u 0
  exact (exact_support q z).mp ⟨n,e⟩

end Greedy.Switch.Phase

module

public import Conjectures.Greedy.Candidates

/-!
# Starting the induction

The trial map is injective, even for a negative last coefficient. Thus
the number of rejected candidates at step n is only linear in n. This
implies the existence of an arbitrarily late window whose relative rise
is small. No prior bound on the ratios of successive terms is used.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ}

/-- A relative rise bound somewhere between N and 2N, for any sufficiently
large N. The estimate also applies if d = 0. -/
theorem Path.calm (h : F.Path a) (K : ℤ) (hk : 1 ≤ K) (N : ℕ)
    (hsize : (8 * (F.d : ℤ) * K * K).toNat * F.d + F.d ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n + F.d ≤ 2*N ∧ K * (a (n+F.d) - a n) ≤ a n := by
  by_contra! bad
  let r := (8 * (F.d : ℤ) * K * K).toNat
  change r * F.d + F.d ≤ N at hsize
  have hr : (r : ℤ) = 8 * (F.d : ℤ) * K * K := by
    unfold r
    exact Int.toNat_of_nonneg (by positivity)
  have grows (j : ℕ) (hjle : j ≤ r) :
      (N : ℤ) < K * (a (N + (j+1)*F.d) - a (N + j*F.d)) := by
    have hj := h.growth (N+j*F.d)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    have hm := Nat.mul_le_mul_right F.d hjle
    exact lt_trans (by omega : (N : ℤ) < a (N+j*F.d)) (bad _ (by omega) (by omega))
  have many (j : ℕ) (hj : j ≤ r) : (j : ℤ) * N < K * a (N+j*F.d) := by
    induction j with
    | zero =>
      have := h.pos N
      simp only [Nat.cast_zero, zero_mul, Nat.add_zero]
      positivity
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have hle : j ≤ r := by omega
      linarith [grows j hle, ih hle]
  let n := N + r * F.d
  have hn : N ≤ n ∧ n + F.d ≤ 2*N := by unfold n; omega
  have slow : a (n+F.d) - a n ≤ (F.d : ℤ) * (8*N) := by
    apply rise
    intro j _ hj
    have := h.coarse j
    unfold n at hj
    omega
  have upper := mul_le_mul_of_nonneg_left slow (show 0 ≤ K by omega)
  have too_fast : a n < K * ((F.d : ℤ) * (8*N)) := lt_of_lt_of_le (bad n hn.1 hn.2) upper
  have ht := mul_lt_mul_of_pos_left too_fast (show 0 < K by omega)
  have hl := many r le_rfl
  rw [hr] at hl
  change _ < K * a n at hl
  linarith

end Greedy.Form

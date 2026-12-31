module

public import FollowUp.ExtremalStability

/-!
# Sublinear and bounded deviation from a greedy run

We phrase the little-o estimate with positive integral tests, so all
assertions can be applied to the two counting functions without casts.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

def Sublinear (f : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ m : ℕ, ∀ x ≥ m, k * f x ≤ x

def UniformlyBounded (f : ℕ → ℕ) : Prop := ∃ m : ℕ, ∀ x, f x ≤ m

variable {w : Window} {a : ℕ → ℤ} {N m : ℕ}

theorem rank_le (a : ℕ → ℤ) (x : ℕ) : rank a x ≤ x := by
  unfold rank
  exact (card_filter_le _ _).trans_eq (card_range x)

theorem deficit_size (w : Window) (a : ℕ → ℤ) (x : ℕ) : deficit w a x ≤ x :=
  (Nat.sub_le _ _).trans (rank_le _ _)

theorem no_error_at_zero (w : Window) (a : ℕ → ℤ) : errors w a 0 = 0 := by
  simp [errors, exceptions, free]

theorem uniform_stability (p : Valid w a N) (h : ∀ x ≤ N, deficit w a x ≤ m) :
    errors w a N ≤ 2*m := by
  by_cases n : N = 0
  · rw [n, no_error_at_zero]
    exact Nat.zero_le _
  obtain ⟨y,lt,t⟩ := stability p le_rfl (by omega)
  have := h N le_rfl
  have := h y lt.le
  omega

theorem bounded_iff (p : ∀ N, Valid w a N) :
    UniformlyBounded (deficit w a) ↔ UniformlyBounded (errors w a) := by
  constructor
  · rintro ⟨m,t⟩
    exact ⟨2*m,fun x => uniform_stability (p x) (fun y _ => t y)⟩
  rintro ⟨m,t⟩
  exact ⟨m,fun x => (deficit_le (p x) le_rfl).trans (t x)⟩

theorem sublinear_iff (p : ∀ N, Valid w a N) :
    Sublinear (deficit w a) ↔ Sublinear (errors w a) := by
  constructor
  · intro u k
    obtain ⟨m,t⟩ := u (2*k)
    refine ⟨(2*k)*m + m + 1,fun x hx => ?_⟩
    obtain ⟨y,lt,e⟩ := stability (p x) le_rfl (by omega)
    have tx := t x (by omega)
    have ty : 2*k*deficit w a y ≤ x := by
      rcases le_total m y with le|le
      · exact (t y le).trans lt.le
      exact (Nat.mul_le_mul_left (2*k) ((deficit_size w a y).trans le)).trans (by omega)
    have b := Nat.mul_le_mul_left k e
    rw [Nat.mul_add] at b
    rw [Nat.mul_assoc] at tx ty
    omega
  intro u k
  obtain ⟨m,t⟩ := u k
  exact ⟨m,fun x hx => (Nat.mul_le_mul_left k (deficit_le (p x) le_rfl)).trans (t x hx)⟩

theorem exact_tail (p : Valid w a N) (h : deficit w a N = 0) (pos : 0 < N)
    (s : Support w N m) (le : m ≤ N) :
    exceptions w a m = exceptions w a N := by
  have u := recent p le_rfl pos s
  exact eq_of_subset_of_card_le (exceptions_mono p.toOrdered le)
    (show errors w a N ≤ errors w a m by omega)

end Greedy.Extremal

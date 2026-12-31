module

public import FollowUp.DriftRepeat

/-!
# When the two bases have a power in common
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

/-- Form the bounded difference at a common positive power. -/
def residue (R : ℕ) (A B : ℤ) (D : ℕ → ℤ) (x : ℕ) :=
  B*D (R*x)-A*D x

theorem residue_block {R : ℕ} (A B : ℤ) (t m : ℕ) :
    block (residue R A B D) t (R^m) =
    B*block D t (R^(m+1))-A*block D t (R^m) := by
  unfold block residue
  rw [pow_succ',mul_left_comm R (t+1),mul_left_comm R t]
  ring

theorem residue_colored (col : Colored r D) (a : ℕ) (A B : ℤ) :
    Colored (r^a) (residue (r^a) A B D) := by
  obtain ⟨σ,f,key,g⟩ := col
  refine ⟨σ,f,key,?_⟩
  intro t u e m
  rw [residue_block,residue_block,← pow_mul,← pow_mul,g t u e,g t u e]

theorem residue_repeat {R n m : ℕ} {A B : ℤ} (cop : IsCoprime B A) (lb : 2≤B)
    (rep : ∀ x, residue R A B D (R^n*x)=residue R A B D (R^m*x)) :
    ∀ x, D (R^n*x)=D (R^m*x) := by
  let V (x : ℕ) := D (R^n*x)-D (R^m*x)
  have step (x : ℕ) : B*V (R*x)=A*V x := by
    have e := rep x
    unfold residue at e
    unfold V
    rw [mul_left_comm (R^n) R,mul_left_comm (R^m) R]
    linarith only [e]
  intro x
  exact sub_eq_zero.mp (integral_growth (D:=V) (F:=fun u => R*u) cop lb step x)

theorem Law.common (h : Law s p q C D) (u : Unbounded D) (den : 2≤q)
    {a b : ℕ} (e : r^a=s^b) (hb : 0<b) : ¬Colored r D := by
  intro col
  have cc := residue_colored col a (p^b) (q^b)
  rw [e] at cc
  obtain ⟨n,m,nm,rep⟩ := repeat_bounded cc (h.exact_scale b)
  have two : 2≤q^b := den.trans (le_self_pow₀ (by have := h.den; omega) hb.ne')
  have eq := residue_repeat h.cop.pow_left.pow_right two rep
  simp only [← pow_mul] at eq
  exact h.no_repeat u (Nat.mul_lt_mul_of_pos_left nm hb) eq

end Greedy.Drift

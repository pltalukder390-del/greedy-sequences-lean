module

public import Conjectures.Greedy.Automatic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Set.Finite.Range

/-!
# Integer functions with an expanding rational dilation law
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

/-- A bounded-error relation at dilation s with multiplier p/q. -/
structure Law (s : ℕ) (p q C : ℤ) (D : ℕ → ℤ) : Prop where
  base : 2≤s
  den : 1≤q
  expand : q<p
  slow : p<q*s
  cop : IsCoprime q p
  pos : 0<C
  zero : D 0=0
  step : ∀ n, |D (n+1)-D n|≤C
  scale : ∀ n, |q*D (s*n)-p*D n|≤C

def Unbounded (D : ℕ → ℤ) : Prop := ∀ M : ℤ, ∃ n, M < |D n|

def block (D : ℕ → ℤ) (t x : ℕ) := D ((t+1)*x)-D (t*x)

/-- Equal colors give identical sums over aligned blocks at every level. -/
def Colored (r : ℕ) (D : ℕ → ℤ) : Prop :=
  ∃ σ : Type, Finite σ ∧ ∃ key : ℕ → σ,
    ∀ t u, key t=key u → ∀ m : ℕ, block D t (r^m)=block D u (r^m)

def error (s : ℕ) (q C : ℤ) : ℤ := (q*s+1)*C

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

theorem walk {n k : ℕ} (step : ∀ t, |D (t+1)-D t|≤C) :
    |D (n+k)-D n|≤(k:ℤ)*C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    have u := abs_sub_le (D (n+k+1)) (D (n+k)) (D n)
    linarith only [u,ih,step (n+k)]

namespace Law
variable (h : Law s p q C D)
include h

theorem qpos : 0<q := by have := h.den; omega

theorem ppos : 0<p := h.qpos.trans h.expand

theorem epos : 0<error s q C := by
  have := h.qpos
  have := h.pos
  unfold error
  positivity

theorem lipschitz {x y : ℕ} (le : x≤y) :
    |D y-D x|≤((y:ℤ)-x)*C := by
  have a := walk (n:=x) (k:=y-x) h.step
  rwa [Nat.add_sub_of_le le,Nat.cast_sub le] at a

theorem origin (y : ℕ) : |D y|≤(y:ℤ)*C := by
  simpa [h.zero] using h.lipschitz (Nat.zero_le y)

theorem rounded (y : ℕ) : |q*D y-p*D (y/s)|≤error s q C := by
  have pos := h.base
  have a : s*(y/s)≤y := Nat.mul_div_le y s
  have b : y-s*(y/s)<s := by
    rw [← Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ (by omega)
  have u := h.lipschitz a
  have w : (y:ℤ)-↑(s*(y/s):ℕ)≤s := by omega
  have e : |q*D y-q*D (s*(y/s))|≤q*(s*C) := by
    rw [← mul_sub,abs_mul,abs_of_pos h.qpos]
    exact mul_le_mul_of_nonneg_left
      (u.trans (mul_le_mul_of_nonneg_right w h.pos.le)) h.qpos.le
  have triangle := abs_sub_le (q*D y) (q*D (s*(y/s))) (p*D (y/s))
  unfold error
  linarith only [triangle,e,h.scale (y/s)]

end Law

end Greedy.Drift

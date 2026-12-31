module

public import FollowUp.OddPairs
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Three consequences of the hole recurrence

Even 2-adic orders are always selected. In the absence of the other
factor, a hole imposes a divisibility condition. A short progression
of seeds gives a converse on a smaller set.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open ShortGaps Several

variable {p q x y : ℕ} {a : ℕ → ℤ}

theorem four_coprime (op : Odd p) : Nat.Coprime p 4 :=
  ((Nat.coprime_two_left.mpr op).symm.pow_right 2)

theorem peel {k : ℕ} (op : Odd p) (e : 4^k*x=p*y) :
    ∃ z, x=p*z ∧ y=4^k*z := by
  have d : p ∣ x := ((four_coprime op).pow_right k).dvd_of_dvd_mul_left ⟨y,e⟩
  obtain ⟨z,t⟩ := d
  refine ⟨z,t,Nat.eq_of_mul_eq_mul_left op.pos ?_⟩
  rw [← e,t]
  ring

theorem Pair.always (h : Pair p q a) (k : ℕ) (u : Odd x) :
    Occurs a ↑(4^k*x) := by
  induction k generalizing x with
  | zero => rw [pow_zero,one_mul]; exact h.odd_selected u
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    by_contra no
    have m : Hole a (4*(4^k*x)) := ⟨by have := u.pos; positivity,no⟩
    rcases (h.recurrence _).mp m with ⟨y,e,t⟩|⟨y,e,t⟩
    · obtain ⟨z,f,rfl⟩ := peel h.left e
      exact t.2 (ih (u.of_dvd_nat ⟨p,by rw [f,mul_comm]⟩))
    obtain ⟨z,f,rfl⟩ := peel h.right e
    exact t.2 (ih (u.of_dvd_nat ⟨q,by rw [f,mul_comm]⟩))

theorem Pair.necessary (h : Pair p q a) (k : ℕ) (avoid : ¬ q ∣ x)
    (m : Hole a (2*4^k*x)) : p^(k+1) ∣ x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at m
    rw [pow_one]
    rcases (h.sources m.1).mp m with u|u
    · obtain ⟨z,_,e,_⟩ := h.factor u
      rw [mul_assoc] at e
      exact ⟨z,by omega⟩
    obtain ⟨z,_,e,_⟩ := h.swap.factor u
    rw [mul_assoc] at e
    exact (avoid ⟨z,by omega⟩).elim
  | succ k ih =>
    rw [show 2*4^(k+1)*x=4*(2*4^k*x) by ring] at m
    rcases (h.recurrence _).mp m with ⟨y,e,t⟩|⟨y,e,_⟩
    · have co := (Nat.coprime_two_left.mpr h.left).symm.mul_right
        ((four_coprime h.left).pow_right k)
      obtain ⟨z,f⟩ := co.dvd_of_dvd_mul_left (show p ∣ 2*4^k*x from ⟨y,e⟩)
      have yy : y=2*4^k*z := by
        apply Nat.eq_of_mul_eq_mul_left h.left.pos
        rw [← e,f]
        ring
      rw [yy] at t
      have nd : ¬ q ∣ z := fun bad => avoid (by rw [f]; exact dvd_mul_of_dvd_right bad _)
      rw [pow_succ',f]
      exact Nat.mul_dvd_mul_left _ (ih nd t)
    have co := (Nat.coprime_two_left.mpr h.right).symm.mul_right
      ((four_coprime h.right).pow_right k)
    exact (avoid (co.dvd_of_dvd_mul_left ⟨y,e⟩)).elim

theorem Pair.seed_out (h : Pair p q a) (u : Odd x) :
    Output (rule p h.left) a ↑(2*p*(1+8*x)) := by
  have z : Occurs a ↑(4*x) := h.always 1 u
  have w := h.odd_selected (show Odd (4*x+1) by rw [Nat.odd_iff]; omega)
  obtain ⟨i,e,f⟩ := h.run.consecutive (show Duo a ↑(4*x) from ⟨z,by simpa using w⟩)
  exact h.generate ⟨i,by rw [valS]; omega⟩

theorem Pair.sufficient (h : Pair p q a) (k : ℕ) (u : Odd x) :
    Hole a (2*4^k*p^(k+1)*(1+8*x)) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one,mul_one]
    exact (h.sources (by have := h.left.pos; positivity)).mpr (.inl (h.seed_out u))
  | succ k ih =>
    rw [show 2*4^(k+1)*p^(k+1+1)*(1+8*x) = 4*p*(2*4^k*p^(k+1)*(1+8*x)) by ring]
    exact h.propagate ih

end Greedy.TwoScales

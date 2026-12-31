module

public import FollowUp.StairRows

/-!
# One whole row per group of shifts, with bounds in both directions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d c i k r j : ℕ} {a b : ℕ → ℕ}

theorem Run.head_bounds (h : Run s d c b a) (k : ℕ) :
    s*a k ≤ holes s b a (s*k) ∧ holes s b a (s*k) ≤ s*a (k+d) := by
  rw [h.toShape.at_head,row]
  simp only [Nat.not_lt_zero,ite_false,Nat.add_zero]
  have l : ∑ _ ∈ range s, a k ≤ ∑ u ∈ range s, a (k+b u) :=
    sum_le_sum fun u _ => h.inc.monotone (by omega)
  have g : ∑ u ∈ range s, a (k+b u) ≤ ∑ _ ∈ range s, a (k+d) :=
    sum_le_sum fun u e => h.inc.monotone (Nat.add_le_add_left (h.bound u (mem_range.mp e)) _)
  simpa using And.intro l g

theorem Run.after (h : Run s d c b a) (k : ℕ) (l : 0 < a k) (r : ℕ) :
    a k < holes s b a (s*k+r) := by
  have e := (h.head_bounds k).1
  have f := h.partition.rise.monotone (show s*k ≤ s*k+r by omega)
  have u := Nat.mul_le_mul_right (a k) h.size
  omega

theorem Run.contract (h : Run s d c b a) (v : Block (holes s b a) (s*k) (s*r)) :
    Block a k r := by
  obtain ⟨u,l,e⟩ := h.zero
  apply Block.of_steps h.inc
  intro t g
  have lt : s*t+u < s*r := by
    have := Nat.mul_le_mul_left s (show t+1 ≤ r by omega)
    rw [Nat.mul_succ] at this
    omega
  have f := v.step lt
  rw [← Nat.add_assoc,← Nat.mul_add,h.copy _ l,e,Nat.add_zero] at f
  exact f

theorem Run.expand (h : Run s d c b a) (v : Block a k (r+d)) :
    Block (holes s b a) (s*k) (s*r) := by
  apply Block.of_steps h.partition.rise
  intro t g
  have e := h.toShape.pos
  have lt := Nat.mod_lt t e
  have w : t/s < r := (Nat.div_lt_iff_lt_mul e).mpr (by rwa [mul_comm])
  have l : t/s + b (t%s) < r+d := by have := h.bound _ lt; omega
  have f := h.copy (k+t/s) lt
  rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,Nat.add_assoc,v.step l] at f
  exact f

end Greedy.Stair

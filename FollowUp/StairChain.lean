module

public import FollowUp.StairEscape

/-!
# Iterating a single gap certificate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d c i j P : ℕ} {a b : ℕ → ℕ}

theorem absorb_padding (l : 2 ≤ s) (h : j ≤ s*s*i+P) : j+P ≤ s*s*(i+P) := by
  have := Nat.mul_le_mul_right P (Nat.mul_le_mul l l)
  rw [Nat.mul_add]
  omega

theorem Run.chain (h : Run s d c b a) (late : c < a i)
    (u : Surplus s d 1 (gap a i)) (k : ℕ) :
    ∃ j, c < a j ∧ j+padding s d c ≤ (s^k)^2*(i+padding s d c) ∧
      Surplus s d (s^k) (gap a j) := by
  induction k with
  | zero => exact ⟨i,late,by simp,u⟩
  | succ k ih =>
    obtain ⟨l,st,e,amp⟩ := ih
    obtain ⟨j,_,v,g,r⟩ := h.escape_step st (pow_pos h.toShape.pos _) amp
    refine ⟨j,g,?_,by rw [pow_succ']; exact r⟩
    exact (absorb_padding h.size v).trans
      ((Nat.mul_le_mul_left (s*s) e).trans_eq (by rw [pow_succ']; ring))

theorem Run.unbounded (h : Run s d c b a) (u : Escape s d c a) : ¬ Bounded a := by
  obtain ⟨i,l,v⟩ := u
  rintro ⟨B,e⟩
  obtain ⟨j,_,_,g⟩ := h.chain l v ((s-1)*B)
  have := Nat.mul_le_mul_left (s-1) (e j)
  have := large_width h.size ((s-1)*B)
  unfold Surplus at g
  omega

theorem Run.unbounded_iff (h : Run s d c b a) : ¬Bounded a ↔ Escape s d c a := by
  refine ⟨?_,h.unbounded⟩
  intro ne
  by_contra bad
  exact ne (h.bounded_of_no_escape bad)

theorem Run.bound_iff (h : Run s d c b a) :
    Bounded a ↔ ∀ i, c < a i → (s-1)*gap a i ≤ s*d+2*(s-1) := by
  rw [← not_iff_not,h.unbounded_iff]
  simp only [Escape,Surplus,not_forall,not_le,exists_prop]
  exact exists_congr fun i => and_congr_right' (by omega)

theorem Run.witness_nonautomatic (h : Run s d c b a)
    (l : c < a i) (e : Surplus s d 1 (gap a i)) (q : ℕ) : ¬Automatic q (Hit a) :=
  h.no_base (h.unbounded ⟨i,l,e⟩) q

end Greedy.Stair

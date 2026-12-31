module

public import FollowUp.StairLift

/-!
# One late gap is a certificate of unbounded growth
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Surplus (s d u g : ℕ) : Prop := u+s*d+2*(s-1) ≤ (s-1)*g

def Escape (s d c : ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ i, c < a i ∧ Surplus s d 1 (gap a i)

variable {s d c i j u g t : ℕ} {a b : ℕ → ℕ}

theorem Surplus.room (e : Surplus s d u g) (l : 0 < u) : d+2 < g := by
  by_contra! h
  have b := Nat.mul_le_mul_right d (show s-1 ≤ s by omega)
  have v := Nat.mul_le_mul_left (s-1) h
  unfold Surplus at e
  linarith only [e,l,b,v]

theorem Surplus.grow (e : Surplus s d u g) (p : 0 < u) (hs : 2 ≤ s)
    (b : amplify s d g ≤ t) : Surplus s d (s*u) t := by
  have l := e.room p
  have eq : g-2-d+2+d = g := by omega
  cases s with
  | zero => omega
  | succ r =>
    unfold Surplus at *
    simp only [Nat.add_one_sub_one] at *
    unfold amplify at b
    have h := Nat.mul_le_mul_left (r+1) e
    have q := Nat.mul_le_mul_left r b
    have aux := congrArg (fun z => (r+1)*r*z) eq
    linarith only [h,q,aux]

theorem Run.escape_step (h : Run s d c b a) (late : c < a i) (p : 0 < u)
    (e : Surplus s d u (gap a i)) :
    ∃ j, i < j ∧ j ≤ s*s*i+padding s d c ∧ c < a j ∧ Surplus s d (s*u) (gap a j) := by
  obtain ⟨j,l,r,v⟩ := h.lift_gap late (e.room p).le
  exact ⟨j,l,r,late.trans (h.inc l),e.grow p h.size v⟩

theorem big_surplus (h : 2 ≤ s) (g : (s-1)*t ≥ (s-1)*(s*d+2*(s-1)+1)) :
    Surplus s d 1 t := by
  have v := Nat.le_mul_of_pos_left (s*d+2*(s-1)+1) (show 0 < s-1 by omega)
  unfold Surplus
  omega

theorem Run.bounded_of_no_escape (h : Run s d c b a) (u : ¬Escape s d c a) : Bounded a := by
  refine ⟨max (a (c+1)) (s*d+2*(s-1)),?_⟩
  intro i
  by_cases l : c < a i
  · apply le_max_of_le_right
    by_contra! bad
    exact u ⟨i,l,big_surplus h.size (Nat.mul_le_mul_left _ (by omega))⟩
  have := start_le h.inc i
  exact le_max_of_le_left ((Nat.sub_le _ _).trans (h.inc.monotone (by omega)))

end Greedy.Stair

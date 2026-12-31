module

public import FollowUp.StairParent

/-!
# An unconditional square-root bound for every staircase
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Quadratic (a : ℕ → ℕ) : Prop := ∃ K, ∀ i, gap a i ^ 2 ≤ K*(i+1)
def Bounded (a : ℕ → ℕ) : Prop := ∃ B, ∀ i, gap a i ≤ B

variable {s d c i j : ℕ} {a b : ℕ → ℕ}

theorem square_transfer {K D : ℕ} (g : gap a i ≤ s*gap a j)
    (ih : gap a j ^ 2 ≤ K*(j-D)) (l : s*s*(j-D) ≤ i-D) :
    gap a i ^ 2 ≤ K*(i-D) := by
  calc
    _ ≤ (s*gap a j)^2 := Nat.pow_le_pow_left g _
    _ = s*s*(gap a j ^ 2) := by ring
    _ ≤ s*s*(K*(j-D)) := Nat.mul_le_mul_left _ ih
    _ = K*(s*s*(j-D)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left K l

theorem Run.shifted_square (h : Run s d c b a) (i : ℕ) (large : charge s d c < i) :
    gap a i ^ 2 ≤ threshold s d c b a ^ 2 * (i-charge s d c) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_or_gt (gap a i) (threshold s d c b a) with t|t
    · exact (Nat.pow_le_pow_left t _).trans (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨j,l,b,g⟩ := h.parent t
    obtain ⟨e,q⟩ := shifted h.size l b
    exact square_transfer g (ih j e l) q

theorem Run.square (h : Run s d c b a) (i : ℕ) :
    gap a i ^ 2 ≤ threshold s d c b a ^ 2 * (i+1) := by
  rcases lt_or_ge (charge s d c) i with l|l
  · exact (h.shifted_square i l).trans (Nat.mul_le_mul_left _ (by omega))
  have v : gap a i ≤ threshold s d c b a := by
    unfold threshold
    exact (h.small l).trans (le_trans (by omega) (Nat.le_mul_of_pos_left _ h.toShape.pos))
  exact (Nat.pow_le_pow_left v _).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem Run.quadratic (h : Run s d c b a) : Quadratic a :=
  ⟨_,h.square⟩

theorem Quadratic.sublinear (q : Quadratic a) (m : ℕ) :
    ∃ N, ∀ i ≥ N, m * gap a i ≤ i := by
  obtain ⟨K,h⟩ := q
  refine ⟨2*m^2*K+1,?_⟩
  intro i l
  have u : i+1 ≤ 2*i := by omega
  have v : (m*gap a i)^2 ≤ i*i := by
    rw [mul_pow]
    calc
      _ ≤ m^2*(K*(i+1)) := Nat.mul_le_mul_left _ (h i)
      _ ≤ m^2*(K*(2*i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
      _ = (2*m^2*K)*i := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  by_contra! bad
  have u := Nat.mul_self_lt_mul_self bad
  rw [pow_two] at v
  omega

end Greedy.Stair

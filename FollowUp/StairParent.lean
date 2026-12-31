module

public import FollowUp.StairContract

/-!
# Backward transmission with a quadratic change in the index
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def threshold (s d c : ℕ) (b a : ℕ → ℕ) :=
  s*(a (charge s d c+1)+holes s b a (c+1)+2)

variable {s d c i j : ℕ} {a b : ℕ → ℕ}

theorem Run.small (h : Run s d c b a) (l : i ≤ charge s d c) :
    gap a i ≤ a (charge s d c+1) := by
  exact (Nat.sub_le _ _).trans (h.inc.monotone (by omega))

theorem Run.parent (h : Run s d c b a) (t : threshold s d c b a < gap a i) :
    ∃ j, charge s d c < j ∧ s*s*j ≤ i+charge s d c ∧ gap a i ≤ s*gap a j := by
  have pos := h.toShape.pos
  have sz := h.size
  unfold threshold at t
  have early : s*a (charge s d c+1) < gap a i :=
    lt_of_le_of_lt (Nat.mul_le_mul_left s (by omega)) t
  have big : s+1 ≤ gap a i := by
    have := Nat.mul_le_mul_left s (show 1 ≤ a (charge s d c+1)+holes s b a (c+1)+2 by omega)
    omega
  have late : charge s d c < i := by
    by_contra! e
    have := (h.small e).trans (Nat.le_mul_of_pos_left _ pos)
    omega
  have l : c ≤ a i := by
    have := start_le h.inc i
    unfold charge at late
    omega
  obtain ⟨k,r,hk,g,_,u⟩ := h.extract l big
  have d0 : holes s b a (c+1) < a k := by
    by_contra! e
    have := h.partition.early hk e
    have f := Nat.mul_le_mul_left s
      (show r+2 ≤ a (charge s d c+1)+holes s b a (c+1)+2 by omega)
    omega
  have l0 := h.partition.rise (show 0 < c+1 by omega)
  have l1 := start_le h.partition.rise (c+1)
  obtain ⟨m,v,_,e⟩ := h.partition.around hk (by omega) (by omega)
  rw [h.back] at e
  have gr := g.trans (Nat.mul_le_mul_left s e)
  refine ⟨_,?_,h.back_rank u v,gr⟩
  by_contra! bad
  have := Nat.mul_le_mul_left s (h.small bad)
  omega

theorem shifted {D : ℕ} (sz : 2 ≤ s) (l : D < j) (h : s*s*j ≤ i+D) :
    j < i ∧ s*s*(j-D) ≤ i-D := by
  have h2 := Nat.mul_le_mul sz sz
  have e := Nat.mul_le_mul_right D h2
  have f := Nat.mul_le_mul_right j h2
  rw [Nat.mul_sub]
  omega

end Greedy.Stair

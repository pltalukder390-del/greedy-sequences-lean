module

public import FollowUp.StairResult

/-!
# Exact endpoints of consecutive blocks between two increasing lists
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a z : ℕ → ℕ} {h i k l r u : ℕ}

theorem Partition.wall (p : Partition h a z) (c : h ≤ a i) (f : z l = a i+1)
    (b : Block z l r) : r+2 ≤ gap a i := by
  have m := gap_add p.inc i
  have n := gap_pos p.inc i
  by_contra! bad
  have e := b (gap a i-1) (by omega)
  have := p.exclusive (x := a (i+1)) ⟨_,rfl⟩ ⟨_,e.trans (by omega)⟩
  omega

theorem Partition.wall_end (p : Partition h a z) (c : h ≤ a i) (f : z l = a i+1)
    (b : Block z l r) (t : 2 ≤ gap z (l+r)) :
    gap a i = r+2 ∧ z (l+r)+1 = a (i+1) := by
  have lower := p.wall c f b
  have m := gap_add p.inc i
  have e := b r le_rfl
  have v := gap_add p.rise (l+r)
  have w := (p.full (z (l+r)+1) (by omega)).mpr
    (no_term p.rise (i := l+r) (by omega) (by omega))
  have hi : a (i+1) ≤ z (l+r)+1 := by
    by_contra! bad
    exact no_term p.inc (i := i) (by omega) bad w
  omega

theorem Partition.filled (p : Partition h a z) (c : h < z l)
    (e : z l+1 = a (k+1)) (g : gap z l = u+1) (pos : 0 < u) :
    z (l+1) = a (k+u)+1 ∧ ∀ j, k < j → j < k+u → gap a j = 1 := by
  obtain ⟨j,v,b⟩ := p.swap.between c.le (by omega)
  have t := p.inc.injective (v.trans e)
  subst j
  have w := b (u-1) (by omega)
  rw [show k+1+(u-1)=k+u by omega] at w
  have := gap_add p.rise l
  exact ⟨by omega,fun _ _ _ => b.inside (by omega) (by omega)⟩

end Greedy.Stair

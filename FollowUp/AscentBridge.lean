module

public import FollowUp.AscentThree

/-!
# Two equal nonunit steps separated only by unit steps
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a z : ℕ → ℕ} {h l t m : ℕ}

/-- A gap index separated from every other nonunit gap index by at
least m positions on both sides. -/
def Isolated (a : ℕ → ℕ) (j m : ℕ) : Prop :=
  m ≤ j+1 ∧ 2 ≤ gap a j ∧ ∀ i, i ≠ j → j < i+m → i < j+m → gap a i = 1

theorem Partition.bridge (p : Partition h a z) (c : h < z l)
    (pos : 0 < m) (l0 : l < t) (left : gap z l = m+1) (right : gap z t = m+1)
    (inner : ∀ v, l < v → v < t → gap z v = 1) : ∃ j, Isolated a j m := by
  obtain ⟨k,v,b⟩ := p.swap.between c.le (by omega)
  let j := k+(m-1)
  have f : a j = z l+m := by
    have w := b (m-1) (by omega)
    unfold j
    omega
  have r := gap_add p.rise l
  have wall : Block z (l+1) (t-(l+1)) := by
    apply Block.of_steps p.rise
    intro i e
    exact inner _ (by omega) (by omega)
  have g := p.wall_end (show h ≤ a j by omega) (by omega) wall
    (by rw [Nat.add_sub_of_le (show l+1 ≤ t by omega)]; omega)
  rw [Nat.add_sub_of_le (show l+1 ≤ t by omega)] at g
  have zt := p.rise l0
  have w := p.filled (by omega : h < z t) g.2 right pos
  refine ⟨j,by unfold j; omega,by omega,?_⟩
  intro i ne hi lo
  rcases lt_or_gt_of_ne ne with lt|lt
  · unfold j at *
    exact b.inside (by omega) (by omega)
  exact w.2 i lt lo

end Greedy.Stair

module

public import FollowUp.AscentReverseResult

/-!
# The initial gap at the boundary of the reverse order
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d : ℕ} {a : ℕ → ℕ}

theorem Run.reverse_source (p : Run 2 (d+1) d (reversePair d) a) (ph : 0 < d) :
    gap (holes 2 (reversePair d) a) (2*d-1) = gap a (2*d) := by
  rw [p.back]
  unfold reversePair
  congr 1
  split <;> omega

theorem Run.reverse_edge (p : Run 2 (d+1) d (reversePair d) a) (o : a 0=d) (ph : 0 < d) :
    gap a (2*d) = 2*d+1 ∧ holes 2 (reversePair d) a (2*d-1)+1 = a (2*d+1) := by
  obtain ⟨b,t,e⟩ := p.reverse_initial o ph
  rw [show d+d=2*d by omega] at b t e
  have wall : Block (holes 2 (reversePair d) a) 0 (2*d-1) := by
    apply Block.of_steps p.partition.rise
    intro i l
    rw [Nat.zero_add,p.back]
    apply b.inside (Nat.zero_le _)
    unfold reversePair
    split <;> omega
  have g := p.partition.wall (show d ≤ a (2*d) by omega) e wall
  have w := p.partition.wall_end (show d ≤ a (2*d) by omega) e wall
    (by rw [Nat.zero_add,p.reverse_source ph]; omega)
  rw [Nat.zero_add] at w
  omega

theorem Run.reverse_fill (p : Run 2 (d+1) d (reversePair d) a) (o : a 0=d) (ph : 0 < d) :
    holes 2 (reversePair d) a (2*d) = a (4*d)+1 ∧
    ∀ i, 2*d < i → i < 4*d → gap a i = 1 := by
  obtain ⟨g,f⟩ := p.reverse_edge o ph
  have first := (p.reverse_first o ph).1
  have high := p.partition.rise.monotone (Nat.zero_le (2*d-1))
  have w := p.partition.filled (by omega) f ((p.reverse_source ph).trans g) (by omega)
  rwa [show 2*d-1+1=2*d by omega,show 2*d+2*d=4*d by omega] at w

end Greedy.Stair

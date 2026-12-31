module

public import FollowUp.AscentReverseFirst

/-!
# The sharp bound is attained at the second large gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d : ℕ} {a : ℕ → ℕ}

theorem Run.reverse_sharp (p : Run 2 (d+1) d (reversePair d) a) (o : a 0=d) (ph : 0 < d) :
    gap a (4*d) = 2*d+2 := by
  obtain ⟨b,_,_⟩ := p.reverse_initial o ph
  obtain ⟨f,r⟩ := p.reverse_fill o ph
  have w : Block (holes 2 (reversePair d) a) (2*d) (2*d) := by
    apply Block.of_steps p.partition.rise
    intro i l
    rw [p.back]
    unfold reversePair
    split
    · exact b.inside (Nat.zero_le _) (by omega)
    exact r _ (by omega) (by omega)
  have lo := p.inc.monotone (Nat.zero_le (4*d))
  have g := p.partition.wall (show d ≤ a (4*d) by omega) f w
  exact le_antisymm (p.reverse_upper o ph le_rfl _) g

theorem Run.reverse_jump (p : Run 2 (d+1) d (reversePair d) a) (o : a 0=d) (ph : 0 < d) :
    a (4*d) = 7*d ∧ a (4*d+1) = 9*d+2 := by
  obtain ⟨_,t,_⟩ := p.reverse_initial o ph
  rw [show d+d=2*d by omega] at t
  obtain ⟨g,f⟩ := p.reverse_edge o ph
  have q := p.reverse_sharp o ph
  have h0 := (p.reverse_fill o ph).1
  have h1 := gap_add p.inc (2*d)
  have h2 := gap_add p.inc (4*d)
  have h3 := gap_add p.partition.rise (2*d-1)
  rw [p.reverse_source ph,show 2*d-1+1=2*d by omega] at h3
  omega

theorem reverse_sharp_start (ph : 0 < d) :
    IsGreatest (Set.range (gap (fromStart 2 (reversePair d) d))) (2*d+2) := by
  have p := fromStart_run (reverse_shape d) ph
  refine ⟨⟨4*d,p.reverse_sharp rfl ph⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact p.reverse_upper rfl ph le_rfl i

end Greedy.Stair

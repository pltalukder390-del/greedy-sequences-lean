module

public import FollowUp.AscentLead

/-!
# The first echo of the top offset
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h r t I j k m : ℕ} {a b : ℕ → ℕ}

theorem Lead.only_top (u : Lead s d h b a I r t)
    (e : j < visit s b I t) (ne : gap (holes s b a) j ≠ 1) :
    ∃ i ≥ I, j = visit s b i r ∧ gap a i ≠ 1 := by
  obtain ⟨i,v,l,_,f,g⟩ := u.run.visit_back j
  have big : I ≤ i := by
    by_contra! bad
    exact ne (g.trans (u.beginRun.inside (Nat.zero_le _) (by omega)))
  by_cases eq : v=r
  · subst v
    exact ⟨i,big,f,g ▸ ne⟩
  have w := (u.second _ l eq).trans (visit_mono s v b big)
  omega

theorem Lead.first_wall (u : Lead s d h b a I r t) :
    Block (holes s b a) 0 (visit s b I r) := by
  apply Block.of_steps u.run.partition.rise
  intro j g
  rw [Nat.zero_add]
  by_contra bad
  obtain ⟨i,l,e,_⟩ := u.only_top (g.trans u.early) bad
  have := visit_mono s r b l
  omega

theorem Lead.root_gap (u : Lead s d h b a I r t) :
    gap a I = visit s b I r+2 ∧ holes s b a (visit s b I r)+1 = a (I+1) := by
  have p := u.run.partition
  have l : h ≤ a I := u.origin ▸ u.run.inc.monotone (Nat.zero_le I)
  have g := p.wall l u.head_end u.first_wall
  have eq := u.run.visit_gap u.top (i := I) ((u.run.bound r u.top).trans u.left.le)
  have w := p.wall_end l u.head_end u.first_wall (by rw [Nat.zero_add,eq]; omega)
  rwa [Nat.zero_add] at w

theorem Lead.root_long (u : Lead s d h b a I r t) :
    b t+2 ≤ visit s b I r+1 := by
  have ht := u.height
  have sz := u.size
  have h' := Nat.le_mul_of_pos_left (I-d) u.run.toShape.pos
  rw [visit,u.high]
  omega

end Greedy.Stair

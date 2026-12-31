module

public import FollowUp.StairPairBound

/-!
# The uniform bound over all bounded starting values is best possible
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d h : ℕ} {a : ℕ → ℕ}

theorem Run.pair_witness (u : Run 2 d (d+1) (pair d) a) (o : a 0 = d+1) :
    a (2*d) = 3*d+1 ∧ a (2*d+1) = 5*d+3 := by
  have first := u.pair_first o (by omega)
  have start := u.initial o (d+d) (by omega)
  have f := start (d+d) le_rfl
  rw [show 0+(d+d)=2*d by omega] at f
  have block := u.expand (r := d) start
  rw [Nat.mul_zero] at block
  obtain ⟨j,l,r,g⟩ := u.partition.swap.around block (by omega) (by omega)
  have hi := u.inc.lt_iff_lt.mp (show a (2*d) < a (j+1) by omega)
  have lo : j ≤ 2*d := by
    by_contra! bad
    have := u.inc bad
    omega
  have e : j=2*d := by omega
  subst j
  have b := u.pair_upper o (by omega) le_rfl (2*d)
  have := gap_add u.inc (2*d)
  omega

theorem sharp_start (d : ℕ) :
    IsGreatest (Set.range (gap (fromStart 2 (pair d) (d+1)))) (2*d+2) := by
  have u := fromStart_run (pair_shape d) (show 0 < d+1 by omega)
  obtain ⟨p,q⟩ := u.pair_witness rfl
  refine ⟨⟨2*d,by unfold gap; omega⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact u.pair_upper rfl (by omega) le_rfl i

theorem pair_uniform (d : ℕ) :
    IsLeast {B : ℕ | ∀ h, 0 < h → Bounded (fromStart 2 (pair d) h) →
      ∀ i, gap (fromStart 2 (pair d) h) i ≤ B} (2*d+2) := by
  constructor
  · intro h p bd i
    have t := fromStart_run (pair_shape d) p
    exact t.pair_upper rfl p ((t.pair_iff rfl p).mp bd) i
  intro B e
  obtain ⟨i,g⟩ := (sharp_start d).1
  have b := ((pair_classification d (d+1) (by omega)).1).mpr le_rfl
  exact g ▸ e (d+1) (by omega) b i

end Greedy.Stair

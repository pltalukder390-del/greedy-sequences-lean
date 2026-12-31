module

public import FollowUp.AscentChain

/-!
# Multiplication of the gap excess at a full step
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h r t I j k m n : ℕ} {a b : ℕ → ℕ}

theorem Climb.wall (v : Climb s b a I r t k m) (u : Lead s d h b a I r t)
    (l : n ≤ visit s b (k+m) r) (e : n ≤ visit s b I t) :
    Block (holes s b a) (visit s b k r+1) (n-(visit s b k r+1)) := by
  apply Block.of_steps u.run.partition.rise
  intro q g
  exact v.unit u (by omega) (by omega) (by omega)

theorem Climb.next_gap (v : Climb s b a I r t k m) (u : Lead s d h b a I r t)
    (e : visit s b (k+m) r < visit s b I t) :
    gap a (k+m) = s*m+1 ∧ holes s b a (visit s b (k+m) r)+1 = a (k+m+1) := by
  have c : h ≤ a (k+m) := u.origin ▸ u.run.inc.monotone (Nat.zero_le (k+m))
  have z := v.wall u le_rfl e.le
  have g := u.run.partition.wall c (v.after u).1 z
  have t0 : b r ≤ k := (u.run.bound _ u.top).trans (v.above u).le
  have f := visit_add t0 s m
  have ml := v.long u
  have w := Nat.le_mul_of_pos_left m u.run.toShape.pos
  have y := u.run.visit_gap u.top (i := k+m) (by omega)
  have hi : visit s b k r+1+(visit s b (k+m) r-(visit s b k r+1)) =
      visit s b (k+m) r := by omega
  have t1 := u.run.partition.wall_end c (v.after u).1 z (by rw [hi,y]; omega)
  rw [hi] at t1
  omega

theorem slope_step (sz : 3 ≤ s) (l : I ≤ k)
    (v : m = (s-1)*(k-I)+n) : s*m = (s-1)*(k+m-I)+n := by
  rw [show k+m-I=k-I+m by omega,Nat.mul_add,show (s-1)*m=s*m-m by
    rw [Nat.sub_mul,one_mul]]
  have := Nat.le_mul_of_pos_left m (show 0 < s by omega)
  omega

theorem Climb.step (v : Climb s b a I r t k m) (u : Lead s d h b a I r t)
    (e : visit s b (k+m) r < visit s b I t) :
    Climb s b a I r t (k+m) (s*m) := by
  obtain ⟨val,edge⟩ := v.next_gap u e
  have sz := v.long u
  exact ⟨v.base.trans (by omega),e,slope_step u.size v.base v.slope,val,edge,
    fun _ l g => (v.after u).2 _ (by omega) l⟩

end Greedy.Stair

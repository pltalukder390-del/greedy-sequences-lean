module

public import FollowUp.PhaseParent

/-!
# An attained lower bound for all heights after the first two
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

def seedCoeff (u : ℕ) : ℤ := 20*(2+(u:ℤ))-4*(6+pairAt initWord u)

theorem seed_table : ∀ u<initWord.length, 10≤seedCoeff u ∧
    3*(2+(u:ℤ))≤5*(seedCoeff u-10)+3 := by decide +kernel

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem seed_trace : Trace a 2 initWord := by
  have q : Mask L a 2 initWord.sum 0 := by
    change Mask L a 2 22 0
    intro t ht lt
    have := (initial r).2.2
    refine ⟨?_,by omega⟩
    rintro ⟨x,e⟩
    unfold mark at e
    have := b_low r x
    omega
  exact (init_check.sound r (at_start r) q).2.2

theorem seed (lo : 2≤j) (hi : j<12) : 10*(L:ℤ)-3≤height L a j := by
  have tr := seed_trace r
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  have l : u<initWord.length := by change u<10; omega
  obtain ⟨d,e⟩ := seed_table u l
  have f := mul_le_mul_of_nonneg_left (show 5≤(L:ℤ) by omega) (sub_nonneg.mpr d)
  rw [height,b,pair_trace tr l,(initial r).2.2]
  unfold seedCoeff at e f
  push_cast
  linarith only [e,f]

theorem low_children :
    height L a (J L a 0)=10*(L:ℤ)-6 ∧ height L a (J L a 1)=10*(L:ℤ)-9 := by
  have z : height L a 0= -12*(L:ℤ) := by
    obtain ⟨x,y,_⟩ := initial r
    rw [height,b,x,show 0+1=1 by decide,y]
    push_cast
    ring
  have e := recurrence r 0
  have o := recurrence r 1
  rw [z,show 0%2=0 by decide,shift] at e
  rw [one r,show 1%2=1 by decide,shift] at o
  push_cast at e o
  constructor <;> linarith only [e,o]

omit r in
theorem shift_bound (h : 5≤L) (i : ℕ) : 20*(L:ℤ)-9≤shift L (i%2) := by
  unfold shift
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;>
    rw [e] <;> push_cast <;> linarith

theorem floor_height (lo : 2≤j) : 10*(L:ℤ)-9≤height L a j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases p : j<12
    · have := seed r lo p
      omega
    obtain ⟨i,l,u⟩ := block r (by omega : 12≤j)
    have m := block_minimum r l u
    rcases (show i=0 ∨ i=1 ∨ 2≤i by omega) with e|e|e
    · rw [e,(low_children r).1] at m; omega
    · rw [e,(low_children r).2] at m; omega
    have := ih i (lt_of_lt_of_le (after_parent r i) l) e
    have := shift_bound h i
    have := recurrence r i
    omega

theorem attained : ∃ j, 2≤j ∧ height L a j=10*(L:ℤ)-9 := by
  have t := (inside r 1).1
  have := after_parent r 1
  exact ⟨J L a 1,by omega,(low_children r).2⟩

end Greedy.Switch.Phase

module

public import FollowUp.SuccessiveLift

/-!
# Transferring coverage to the entire integer line

The common shift r(r+1)P keeps every hole in the same class for both
output streams. The preimage window can then be moved back.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r : ℕ} {x : ℤ}

namespace Lift

variable (p : Lift a b)
include p

theorem miss (inc : StrictMono a) (no : ¬ Selected b x) (n : ℕ) (hi : a p.u < x+p.P*n) :
    ¬ Occurs a (x+p.P*n) := by
  rintro ⟨i,eq⟩
  have late := inc.lt_iff_lt.mp (hi.trans_eq eq.symm)
  have v := p.same (i-p.u)
  rw [Nat.add_sub_of_le late.le,eq] at v
  apply no
  refine ⟨↑(i-p.u:ℕ)-p.H*n,?_⟩
  have t := p.move (↑(i-p.u:ℕ)-p.H*n) n
  rw [sub_add_cancel,v] at t
  exact add_right_cancel t.symm

theorem high (hr : 2 ≤ r) (x z : ℤ) :
    ∃ n : ℕ, z < x+p.P*↑(r*((r+1)*n):ℕ) := by
  let k := (z-x+1).toNat
  have first : k ≤ (r+1)*k := Nat.le_mul_of_pos_left k (by omega)
  have second : (r+1)*k ≤ r*((r+1)*k) := Nat.le_mul_of_pos_left _ (by omega)
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ p.P by have := p.pos; omega)
    (Int.natCast_nonneg (r*((r+1)*k)))
  refine ⟨k,?_⟩
  change z < x+p.P*↑(r*((r+1)*(z-x+1).toNat):ℕ)
  unfold k at *
  omega

theorem system (hr : 2 ≤ r) (h : Run (consecutive r) (consecutive (r+1)) a) :
    System r b := by
  have hr' : 2 ≤ r+1 := by omega
  have f := is_rule hr
  have g := is_rule hr'
  refine ⟨hr,p.inc h.inc,p.excludes (by omega) (h.avoids f.wide),
    p.excludes (by omega) (h.swap.avoids g.wide),?_⟩
  intro x no
  let F := (consecutive r).value a p.u
  let G := (consecutive (r+1)).value a p.u
  obtain ⟨n,big⟩ := p.high hr x (max (a p.u) (max F G))
  let y := x+p.P*↑(r*((r+1)*n):ℕ)
  have hi : a p.u < y := (le_max_left ..).trans_lt big
  have late : max F G < y := (le_max_right ..).trans_lt big
  rcases h.cover f g ((h.pos _).trans hi) (p.miss h.inc no _ hi) with u|u
  · have bound : F < y := (le_max_left ..).trans_lt late
    have eq : y=x+r*(p.P*↑((r+1)*n:ℕ)) := by unfold y; push_cast; ring
    change Output _ _ y at u
    rw [eq] at bound u
    exact Or.inl (p.pulls hr h.inc _ bound u)
  have bound : G < y := (le_max_right ..).trans_lt late
  have eq : y=x+↑(r+1:ℕ)*(p.P*↑(r*n:ℕ)) := by unfold y; push_cast; ring
  change Output _ _ y at u
  rw [eq] at bound u
  exact Or.inr (p.pulls hr' h.inc _ bound u)

end Lift

theorem of_period (hr : 2 ≤ r) (h : Run (consecutive r) (consecutive (r+1)) a)
    (ev : Trap.Eventual (fun n => Occurs a n)) : ∃ b, System r b := by
  obtain ⟨b,⟨p⟩⟩ := lift_tail h ev
  exact ⟨b,p.system hr h⟩

end Greedy.Successive

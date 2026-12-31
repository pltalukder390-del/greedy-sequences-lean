module

public import FollowUp.AscentMany

/-!
# Distances between the three copies of the last large gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d h r t I k m j v : ℕ} {a b : ℕ → ℕ}

theorem Lead.third (u : Lead 3 d h b a I r t) :
    ∃ v < 3, v ≠ r ∧ v ≠ t ∧ b v = 0 ∧ visit 3 b I t < visit 3 b I v := by
  have tr := u.other
  have sr := u.top
  have st := u.next
  let v := 3-r-t
  have vv : v < 3 ∧ v ≠ r ∧ v ≠ t := by unfold v; omega
  obtain ⟨sv,nr,nt⟩ := vv
  have low := u.second v sv nr
  have e := visit_id (i := I) (b := b) st sv
  refine ⟨v,sv,nr,nt,?_,low.lt_of_ne (fun h => nt (e h).symm)⟩
  have bound : b v ≤ b t := by
    by_contra! bad
    exact low.not_gt (visit_order sv bad ((u.run.bound v sv).trans u.left.le))
  obtain ⟨i,w,z⟩ := u.run.zero
  have l := u.lower
  have g := u.high
  have : i=r ∨ i=t ∨ i=v := by omega
  rcases this with eq|eq|eq <;> subst i <;> omega

theorem LastTop.size_three (e : LastTop 3 b a I r t k m) (u : Lead 3 d h b a I r t)
    (bd : Bounded a) :
    d+b t+4 ≤ m ∧ 2*b t+6 ≤ d := by
  have f := e.1.balance_bound u
  obtain ⟨v,l⟩ := e.bounds u bd
  have x := critical_cap (by decide) v
  have y := critical_cap (by decide) l
  norm_num at f x y
  have w : 3*(d+b t)+10 ≤ 3*m := by omega
  have z : d+b t+4 ≤ m := by omega
  exact ⟨z,by omega⟩

theorem Lead.three_order (u : Lead 3 d h b a I r t)
    (sv : v < 3) (z : b v = 0) (g : visit 3 b I t < visit 3 b I v)
    (sz : d+b t+4 ≤ m) (wide : 2*b t+6 ≤ d) (l : d ≤ j) :
    visit 3 b j r+critical 3 d ≤ visit 3 b j t ∧
    visit 3 b j t < visit 3 b j v ∧
    visit 3 b j v < visit 3 b j r+3*m ∧
    visit 3 b j v < visit 3 b j t+3*(b t+1) := by
  have sr := u.top
  have st := u.next
  have d0 := u.left
  have f := u.high
  unfold visit at *
  simp only [critical]
  omega

end Greedy.Stair

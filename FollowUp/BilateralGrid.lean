module

public import FollowUp.BilateralExclusions
public import FollowUp.TwoOrThree

/-!
# The 44 settled cases of the grid of size 56

The complement is explicit. It is outside the scope of this test.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Several Thirds Columns

def remaining : List Triple :=
  [(1,1,0),(1,1,1),(1,3,0),(1,3,3),(2,3,0),(2,3,3),
   (3,1,0),(3,1,1),(4,1,0),(4,1,1),(4,3,0),(4,3,3)]

set_option maxRecDepth 6000 in
theorem partition : grid23.filter (fun t => !keep23 t && !(exclusions.contains t)) = remaining ∧
    remaining.Nodup ∧ remaining.length = 12 := by decide +kernel

theorem eventual_three {a : ℕ → ℤ} (v : PeriodThree a) :
    Trap.Eventual (fun n => Occurs a n) := by
  obtain ⟨t,u⟩ := v
  refine ⟨t.toNat,3,by decide,?_⟩
  intro x hx
  simpa only [Nat.cast_add,Nat.cast_ofNat] using u x (by omega)

theorem classify {d e j : ℕ} {a : ℕ → ℤ} (p : (d,e,j) ∈ grid23)
    (r : (d,e,j) ∉ remaining) (h : Run (marks d []) (marks e [j]) a) :
    Trap.Eventual (fun n => Occurs a n) ↔ d=1 ∧ e%2=0 ∧ j%2=0 := by
  have k : PeriodThree a ↔ d=1 ∧ e%2=0 ∧ j%2=0 := by
    simp [periodic23 p h,List.mem_filter,p,keep23]
  refine ⟨?_,fun t => eventual_three (k.mpr t)⟩
  intro ev
  by_contra neg
  apply r
  rw [← partition.1,List.mem_filter]
  have nr : (d,e,j) ∉ exclusions := fun z => nonperiodic z h ev
  simp [p,keep23,neg,nr]

end Greedy.Bilateral

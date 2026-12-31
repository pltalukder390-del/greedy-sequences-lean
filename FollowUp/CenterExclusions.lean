module

public import FollowUp.ColumnSoundness

/-!
# Nonperiodicity on the (2,3) grid

Each listed triple is checked by reduction in the kernel. No finite
prefix of the observed membership word enters these proofs.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Columns
open Several Thirds

abbrev Triple := ℕ × ℕ × ℕ

def group1 : List Triple :=
  [(1,2,1),(1,3,1),(1,3,2),(1,4,1),(1,4,3)]

def group2 : List Triple :=
  [(2,1,0),(2,1,1),(2,2,0),(2,2,1),(2,2,2),(2,3,1),(2,3,2),
   (2,4,0),(2,4,1),(2,4,2),(2,4,3),(2,4,4)]

def group3 : List Triple :=
  [(3,2,1),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(3,4,1),(3,4,3)]

def group4 : List Triple :=
  [(4,2,0),(4,2,1),(4,2,2),(4,3,1),(4,3,2),(4,4,0),(4,4,1),(4,4,2),(4,4,3),(4,4,4)]

def rejected := group1 ++ group2 ++ group3 ++ group4

def fails (u : Triple) : Bool :=
  let (d,e,j) := u
  allowed (max d e) d e j == 0

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem first_group : group1.all fails = true := by decide +kernel
theorem second_group : group2.all fails = true := by decide +kernel
theorem third_group : group3.all fails = true := by decide +kernel
theorem fourth_group : group4.all fails = true := by decide +kernel

theorem certified : rejected.all fails = true := by
  simp [rejected,List.all_append,first_group,second_group,third_group,fourth_group]

theorem size : rejected.length = 34 ∧ rejected.Nodup ∧
    ∀ u ∈ rejected, u ∈ grid23 ∧ keep23 u = false := by decide +kernel

theorem nonperiodic {a : ℕ → ℤ} {d e j : ℕ} (r : (d,e,j) ∈ rejected)
    (h : Run (marks d []) (marks e [j]) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  obtain ⟨hd,ld,he,le,hj⟩ := within23.mp (size.2.2 _ r).1
  have v := List.all_eq_true.mp certified _ r
  change (allowed (max d e) d e j == 0) = true at v
  exact exclude hd he hj h (le_max_left ..) (le_max_right ..) (by omega) (eq_of_beq v)

end Greedy.Columns

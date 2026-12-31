module

public import FollowUp.BilateralBlock

/-!
# Surviving blocks for a first rule at distance three

With a partner of degree four there is only one candidate. In degree
two, one outer entry can change but all terms on the positive side
are fixed. A reversal handles the other orientation.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Columns

variable {b : ℤ → ℤ} {m d e j r : ℕ}

def decodedList (m r : ℕ) :=
  (List.range (2*m)).map fun i => (read r (offset m i):ℤ)-read r (center m)

theorem exactList (p : Encoding m d e j (block b m) r) :
    (List.range (2*m)).map (block b m) = decodedList m r := by
  apply List.map_congr_left
  intro i hi
  exact decoded p (List.mem_range.mp hi)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem small_candidates : allowed 3 3 2 0 = ((2^273) ||| (2^274)) := by decide +kernel
theorem large_candidates : allowed 4 3 4 0 = 2^1092 ∧
    allowed 4 3 4 2 = 2^1092 ∧ allowed 4 3 4 4 = 2^1092 := by decide +kernel

theorem small_values : decodedList 3 273 = [-4,-2,-1,1,2,4] ∧
    decodedList 3 274 = [-5,-2,-1,1,2,4] := by decide +kernel

theorem large_values : decodedList 4 1092 = [-5,-4,-2,-1,1,2,4,5] := by decide +kernel

theorem initial_two (p : Pattern 3 2 0 b) :
    (b (-3)= -4 ∨ b (-3)= -5) ∧ b (-2)= -2 ∧ b (-1)= -1 ∧
    b 0=1 ∧ b 1=2 ∧ b 2=4 := by
  obtain ⟨i,h,u⟩ := p.encodes (m := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have v := exactList h
  rw [small_candidates,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow] at u
  simp only [Bool.or_eq_true,decide_eq_true_eq] at u
  rw [show List.range (2*3)=[0,1,2,3,4,5] by decide] at v
  rcases u with rfl|rfl
  · rw [small_values.1] at v
    simp [block] at v
    omega
  rw [small_values.2] at v
  simp [block] at v
  omega

theorem initial_four (p : Pattern 3 4 j b) (even : j=0 ∨ j=2 ∨ j=4) :
    b (-4)= -5 ∧ b (-3)= -4 ∧ b (-2)= -2 ∧ b (-1)= -1 ∧
    b 0=1 ∧ b 1=2 ∧ b 2=4 ∧ b 3=5 := by
  obtain ⟨i,h,u⟩ := p.encodes (m := 4) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have mask : allowed 4 3 4 j=2^1092 := by
    rcases even with rfl|rfl|rfl
    · exact large_candidates.1
    · exact large_candidates.2.1
    exact large_candidates.2.2
  rw [mask,Nat.testBit_two_pow,decide_eq_true_eq] at u
  have v := exactList h
  rw [← u,large_values,show List.range (2*4)=[0,1,2,3,4,5,6,7] by decide] at v
  simp [block] at v
  omega

end Greedy.Bilateral

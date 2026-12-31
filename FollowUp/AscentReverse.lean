module

public import FollowUp.AscentGeneral

/-!
# Reversing the two moves deletes just the first mark of another pair
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def reversePair (d i : ℕ) := if i = 0 then 0 else d+1

theorem reverse_shape (d : ℕ) : Shape 2 (d+1) (reversePair d) := by
  refine ⟨by decide,?_,0,by decide,by simp [reversePair]⟩
  intro u _
  unfold reversePair
  split <;> omega

theorem reverse_even (d : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    holes 2 (reversePair d) a (2*k) = a k+a (k+d+1) := by
  rw [(reverse_shape d).at_head]
  simp [row,sum_range_succ,reversePair,Nat.add_assoc]

theorem reverse_odd (d : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    holes 2 (reversePair d) a (2*k+1) = a (k+1)+a (k+1+d) := by
  rw [(reverse_shape d).at_row a k (by decide : 1 ≤ 2)]
  simp [row,sum_range_succ,reversePair,Nat.add_assoc,Nat.add_comm d 1]

theorem reverse_shift (d : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    holes 2 (reversePair d) a j = holes 2 (pair d) a (j+1) := by
  rcases show (∃ k, j=2*k) ∨ (∃ k, j=2*k+1) by
    by_cases h : j%2 = 0
    · exact Or.inl ⟨j/2,by omega⟩
    exact Or.inr ⟨j/2,by omega⟩ with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [reverse_even,odd_hole]
  rw [reverse_odd,show 2*k+1+1=2*(k+1) by omega,even_hole]

variable {a : ℕ → ℕ} {d h : ℕ}

theorem Run.reverse_first (p : Run 2 (d+1) h (reversePair d) a) (o : a 0=h) (ph : 0 < h) :
    holes 2 (reversePair d) a 0 = 2*h+d+1 ∧
    holes 2 (pair d) a 0 = 2*h+d := by
  have t := reverse_even d a 0
  have w := even_hole d a 0
  simp only [Nat.mul_zero,Nat.zero_add,o] at t w
  have g := first_sum p.inc (d+1)
  have b := p.initial o (d+1) (by omega)
  have f := b (d+1) le_rfl
  have e := b d (by omega)
  rw [Nat.zero_add] at f e
  omega

theorem Run.reverse_run (p : Run 2 (d+1) h (reversePair d) a) (o : a 0=h) (ph : 0 < h) :
    Run 2 d (2*h+d) (pair d) a := by
  refine ⟨pair_shape d,p.inc,?_⟩
  intro x l
  rw [p.full x (by omega)]
  apply not_congr
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i+1,(reverse_shift d a i).symm.trans e⟩
  rintro ⟨i,e⟩
  cases i with
  | zero => have := (p.reverse_first o ph).2; omega
  | succ i => exact ⟨i,(reverse_shift d a i).trans e⟩

theorem reverse_block (p : Run 2 (d+1) h (reversePair d) a) (o : a 0=h) (ph : 0 < h)
    {l m : ℕ} (x : Block (holes 2 (reversePair d) a) l m) (g : 2*d+1 ≤ m) :
    Block a ((l+1)/2) (2*d+1) := by
  apply (p.reverse_run o ph).pair_block (l+1) _ g
  intro t lt
  rw [show l+1+t=l+t+1 by omega,← reverse_shift,← reverse_shift]
  exact x t lt

end Greedy.Stair

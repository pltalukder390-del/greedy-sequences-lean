module

public import FollowUp.StairBlocks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The exact order of the marks in a staircase
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d c i k r : ℕ} {a b : ℕ → ℕ}

theorem row_next {s : ℕ} (inc : StrictMono a) (k : ℕ) (l : r < s) :
    row s b a k (r+1) = row s b a k r + gap a (k+b r) := by
  have eq (u : ℕ) :
      a (k+b u+(if u < r+1 then 1 else 0)) =
        a (k+b u+(if u < r then 1 else 0)) + if r=u then gap a (k+b r) else 0 := by
    by_cases e : r = u
    · subst u
      simp [gap_add inc]
    have : u < r+1 ↔ u < r := by omega
    simp [e,this]
  simp only [row,eq,sum_add_distrib]
  simp [l]

theorem row_last (s : ℕ) (a b : ℕ → ℕ) (k : ℕ) : row s b a k s = row s b a (k+1) 0 := by
  unfold row
  refine sum_congr rfl ?_
  intro u l
  have := mem_range.mp l
  congr 1
  split_ifs <;> omega

theorem Shape.at_head (h : Shape s d b) (a : ℕ → ℕ) (k : ℕ) :
    holes s b a (s*k) = row s b a k 0 := by
  rw [holes,Nat.mul_div_cancel_left _ h.pos,Nat.mul_mod_right]

theorem Shape.at_row (h : Shape s d b) (a : ℕ → ℕ) (k : ℕ) (l : r ≤ s) :
    holes s b a (s*k+r) = row s b a k r := by
  rcases lt_or_eq_of_le l with e|e
  · rw [holes,Nat.mul_add_div h.pos,Nat.div_eq_of_lt e,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt e]
  subst r
  rw [← Nat.mul_succ,h.at_head,row_last]

theorem Shape.move (h : Shape s d b) (inc : StrictMono a) (k : ℕ) (l : r < s) :
    holes s b a (s*k+r+1) = holes s b a (s*k+r) + gap a (k+b r) := by
  rw [Nat.add_assoc,h.at_row a k (show r+1 ≤ s by omega),h.at_row a k l.le,
    row_next inc k l]

theorem Shape.step (h : Shape s d b) (inc : StrictMono a) (i : ℕ) :
    holes s b a (i+1) = holes s b a i + gap a (i/s+b (i%s)) := by
  have e := h.move inc (i/s) (Nat.mod_lt i h.pos)
  rw [Nat.div_add_mod] at e
  exact e

theorem Shape.rise (h : Shape s d b) (inc : StrictMono a) : StrictMono (holes s b a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [h.step inc]
  exact Nat.lt_add_of_pos_right (gap_pos inc _)

theorem Run.partition (h : Run s d c b a) : Partition c a (holes s b a) :=
  ⟨h.inc,h.toShape.rise h.inc,h.full⟩

theorem Run.copy (h : Run s d c b a) (k : ℕ) (l : r < s) :
    gap (holes s b a) (s*k+r) = gap a (k+b r) := by
  have e := h.toShape.move h.inc k l
  unfold gap at *
  omega

theorem Run.back (h : Run s d c b a) (i : ℕ) :
    gap (holes s b a) i = gap a (i/s+b (i%s)) := by
  have e := h.toShape.step h.inc i
  unfold gap at *
  omega

end Greedy.Stair

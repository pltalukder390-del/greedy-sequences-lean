module

public import FollowUp.AscentBlocks

/-!
# All copies of one gap and the first two positions in a row
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def visit (s : ℕ) (b : ℕ → ℕ) (i r : ℕ) := s*(i-b r)+r

variable {s d h r t k i j m : ℕ} {a b : ℕ → ℕ}

theorem Run.visit_gap (p : Run s d h b a) (l : r < s) (e : b r ≤ i) :
    gap (holes s b a) (visit s b i r) = gap a i := by
  simpa [visit,Nat.sub_add_cancel e] using p.copy (i-b r) l

theorem Run.visit_back (p : Run s d h b a) (m : ℕ) :
    ∃ i r, r < s ∧ b r ≤ i ∧ m = visit s b i r ∧
      gap (holes s b a) m = gap a i := by
  refine ⟨m/s+b (m%s),m%s,Nat.mod_lt m p.toShape.pos,Nat.le_add_left _ _,?_,p.back m⟩
  simp only [visit,Nat.add_sub_cancel,Nat.div_add_mod]

theorem visit_add (l : b r ≤ i) (s n : ℕ) :
    visit s b (i+n) r = visit s b i r + s*n := by
  unfold visit
  rw [show i+n-b r=i-b r+n by omega,Nat.mul_add]
  omega

theorem visit_mono (s r : ℕ) (b : ℕ → ℕ) (l : i ≤ j) :
    visit s b i r ≤ visit s b j r :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right l _)) _

theorem visit_strict (sr : r < s) (bi : b r ≤ i) (lt : i < j) :
    visit s b i r < visit s b j r := by
  have := Nat.mul_lt_mul_of_pos_left (show i-b r < j-b r by omega) (show 0 < s by omega)
  unfold visit
  omega

theorem visit_order (l : r < s) (u : b t < b r) (big : b r ≤ i) :
    visit s b i r < visit s b i t := by
  have h := Nat.mul_le_mul_left s (show i-b r+1 ≤ i-b t by omega)
  rw [Nat.mul_succ] at h
  unfold visit
  omega

theorem visit_id (l : r < s) (v : t < s) (e : visit s b i r = visit s b i t) :
    r = t := by
  have w := congrArg (fun x => x%s) e
  simpa [visit,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt v] using w

end Greedy.Stair

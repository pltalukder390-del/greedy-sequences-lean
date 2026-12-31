module

public import FollowUp.DriftAlign

/-!
# Transferring equal block sums to translated intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}
variable {t k x y : ℕ}

def distance (s : ℕ) (q C : ℤ) (t : ℕ) : ℤ :=
  4*((↑(2*t+3:ℕ):ℤ)*C+error s q C)

namespace Law
variable (h : Law s p q C D)
include h

/-- The bound is independent of x, k, and the location y in a span of length k. -/
theorem transfer (hr : 1<r) (nc : ¬Common r s) (xp : 0<x) (kp : 0<k)
    (lo : k*x≤y) (hi : y≤k*x+k)
    (same : ∀ m, block D t (r^m)=block D k (r^m)) :
    |block D t x-(D (y+x)-D y)|≤distance s q C t := by
  obtain ⟨a,b,u,v⟩ := aligned hr h.base nc kp xp lo hi
  let K := 2*t+3
  have approx {z n : ℕ} (w : Near (s^b) z n K) :=
    abs_le.mp (h.coarse b z n K w.1 w.2)
  have l₁ := approx ((u.times t).larger (show t*2≤K by unfold K; omega))
  have l₂ := approx ((u.times (t+1)).larger (show (t+1)*2≤K by unfold K; omega))
  have l₃ := approx (v.larger (show 1≤K by unfold K; omega))
  have l₄ := approx ((v.plus u).larger (show 1+2≤K by unfold K; omega))
  have e := same a
  unfold block at e
  rw [Nat.succ_mul k] at e
  have e' : q^b*(D ((t+1)*r^a)-D (t*r^a))=q^b*(D (k*r^a+r^a)-D (k*r^a)) :=
    congrArg (q^b*·) e
  apply le_of_mul_le_mul_left _ (pow_pos h.ppos b)
  rw [← abs_of_pos (pow_pos h.ppos b),← abs_mul,abs_of_pos (pow_pos h.ppos b),abs_le]
  unfold block distance
  unfold K at l₁ l₂ l₃ l₄
  constructor <;> linarith only [l₁.1,l₁.2,l₂.1,l₂.2,l₃.1,l₃.2,l₄.1,l₄.2,e']

end Law

end Greedy.Drift

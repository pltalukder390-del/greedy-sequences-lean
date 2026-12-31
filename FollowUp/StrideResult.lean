module

public import FollowUp.StrideFamily
public import FollowUp.StrideInteger

/-!
# Certified examples and an exact zero of the cubic
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {Q F : Form} {s N T A : ℕ}

theorem checked (fp : Positive F) (unit : Q.slope=1)
    (f : Focus Q s N) (z : 1<Q.last) (c : test Q s N T A) :
    (∃! a, Q.Run a ∧ PeriodicGaps a) ∧
    (∃! a, Run F Q a) ∧ ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G :=
  combined fp unit f z (pass_of_certificate f (test_iff.mp c))

set_option maxHeartbeats 4500000 in
theorem longer : test (four 13 14) 1 13 3 116 ∧ ¬test (four 13 14) 1 13 1 116 := by
  constructor <;> decide +kernel

theorem beyond_square (fp : Positive F) :
    4*(four 13 14).last*fee (four 13 14) 1 0 < 13^2 ∧
    (∃! a, (four 13 14).Run a ∧ PeriodicGaps a) ∧
    (∃! a, Run F (four 13 14) a) ∧
    ∃ G : ℤ, ∀ a, Run F (four 13 14) a → ∀ i, diff a i≤G := by
  have f : Focus (four 13 14) 1 13 := four_focus (by decide) (by decide)
  exact ⟨by decide,checked fp (four_unit _ _) f (by decide) longer.1⟩

theorem double_root (t : ℝ) :
    profile (four 8 12) 1 11 t = (1-2*t)^2*(3-2*t) := by
  have e := cubic 8 11 t
  norm_num at e
  rw [e]
  ring

theorem zero_fails :
    (∀ t : ℝ, 0≤t → t≤1 → 0≤profile (four 8 12) 1 11 t) ∧
      ¬∃ T A, test (four 8 12) 1 11 T A := by
  constructor
  · intro t _ hu
    rw [double_root]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have f : Focus (four 8 12) 1 11 := four_focus (by decide) (by decide)
  rw [← finite_iff f (by decide)]
  intro h
  have u := h (1/2) (by norm_num) (by norm_num)
  rw [double_root] at u
  norm_num at u

end Greedy.Mixed.Stride

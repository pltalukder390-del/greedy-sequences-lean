module

public import FollowUp.OrderCompare

/-!
# Optimality for independent gap fractions and a switch inequality
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

def step (t x v : ℝ) := max v ((1-t)*v+t*x)

theorem step_mono {t v w : ℝ} (h : t≤1) (x : ℝ) (vw : v≤w) :
    step t x v ≤ step t x w :=
  max_le_max vw (add_le_add (mul_le_mul_of_nonneg_left vw (sub_nonneg.mpr h)) le_rfl)

theorem swap {t x y : ℝ} (ht : 0≤t) (hu : t≤1) (xy : x≤y) (v : ℝ) :
    step t x (step t y v) ≤ step t y (step t x v) := by
  have m := sub_nonneg.mpr hu
  have l : v≤step t x v := le_max_left _ _
  have a := step_mono hu y l
  have b : (1-t)*step t x v+t*y ≤ step t y (step t x v) := le_max_right _ _
  refine max_le a (le_trans ?_ b)
  have small := mul_le_mul_of_nonneg_left xy ht
  rcases le_total ((1-t)*v+t*y) v with lo|hi
  · rw [step,max_eq_left lo]
    exact add_le_add (mul_le_mul_of_nonneg_left l m) small
  rw [step,max_eq_right hi]
  have u : (1-t)*v+t*x≤step t x v := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left u m,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr xy)]

/-- Evaluate a profile of independently chosen fractions. -/
def value (Q : Form) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (1-s j)*value Q s j+s j*(pref Q j:ℝ)

noncomputable def pick (Q : Form) (t : ℝ) (j : ℕ) : ℝ :=
  if env Q t j≤(pref Q j:ℝ) then t else 0

variable {Q : Form} {t : ℝ}

theorem attained (Q : Form) (t : ℝ) (m : ℕ) :
    value Q (pick Q t) m = env Q t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [value,ih,env,pick]
    split
    · rename_i h
      rw [max_eq_left (sub_nonneg.mpr h)]
      ring
    rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    ring

theorem upper (Q : Form) (hu : t≤1)
    (s : ℕ → ℝ) (m : ℕ) (bounds : ∀ j<m, 0≤s j ∧ s j≤t) :
    value Q s m≤env Q t m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    obtain ⟨l,u⟩ := bounds m (by omega)
    have old := ih (fun j hj => bounds j (by omega))
    have a := mul_le_mul_of_nonneg_left old (sub_nonneg.mpr (u.trans hu))
    have b := mul_le_mul_of_nonneg_left (le_max_left ((pref Q m:ℝ)-env Q t m) 0) l
    have c := mul_le_mul_of_nonneg_right u (le_max_right ((pref Q m:ℝ)-env Q t m) 0)
    rw [value,env]
    linarith

theorem optimal (Q : Form) (ht : 0≤t) (hu : t≤1) (m : ℕ) :
    (∃ s, (∀ j<m, 0≤s j ∧ s j≤t ∧ (s j=0 ∨ s j=t)) ∧ value Q s m=env Q t m) ∧
    ∀ s, (∀ j<m, 0≤s j ∧ s j≤t) → value Q s m≤env Q t m := by
  refine ⟨⟨pick Q t,?_,attained Q t m⟩,fun s => upper Q hu s m⟩
  intro j _
  unfold pick
  split <;> simp [ht]

end Greedy.Mixed.Ordered

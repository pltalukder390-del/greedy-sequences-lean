module

public import Conjectures.Greedy.Automatic
public import Conjectures.Greedy.Survival

/-!
# A short proof for the backward pair (p,1-p), p ≥ 2

Set q = p-1.  A gap of size greater than p would force p terms
in the same arithmetic progression of step q behind its origin.
The successor of the nearest one gives a forbidden value in that
progression, contradicting the avoidance property.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Unit

def backward (p : ℤ) (hp : 2 ≤ p) : Form where
  d := 1
  c _ := p
  last := 1-p
  last_ne := by omega

variable {p : ℤ} {hp : 2 ≤ p} {a : ℕ → ℤ}

theorem backward_sum (p : ℤ) (hp : 2 ≤ p) : (backward p hp).slope = 1 := by
  simp [Form.slope,backward]

theorem backward_trial (hp : 2 ≤ p) (a : ℕ → ℤ) (i : ℕ) (x : ℤ) :
    (backward p hp).trial a i x = a i - (p-1)*(x-a i) := by
  simp [Form.trial,backward]
  ring

theorem backward_value (hp : 2 ≤ p) (a : ℕ → ℤ) (i : ℕ) :
    (backward p hp).value a i = a i - (p-1)*(a (i+1)-a i) :=
  backward_trial hp a i _

theorem backward_infinite (hp : 2 ≤ p) :
    (backward p hp).Run (backward p hp).compute :=
  Form.survives_of_last _ (by change 1-p ≠ 1; omega)

/-- Every skipped candidate of size g corresponds to the occupied point
a(i) - (p-1)*g. Old outputs are all behind a(i). -/
theorem backward_skipped (h : (backward p hp).Run a) (i : ℕ) {g : ℤ}
    (hg : 0 < g) (hskip : g < a (i+1)-a i) :
    Occurs a (a i - (p-1)*g) := by
  by_contra bad
  have ht : (backward p hp).trial a i (a i+g) = a i - (p-1)*g := by
    rw [backward_trial,add_sub_cancel_left]
  have ok : (backward p hp).Legal a i (a i+g) := by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [backward_value]
      have := h.inc hj
      have := mul_pos (show 0 < p-1 by omega)
        (show 0 < a (j+1)-a j by have := h.inc (show j < j+1 by omega); omega)
      omega
    · rw [ht]
      have := mul_pos (show 0 < p-1 by omega) hg
      omega
    · intro j _ he
      rw [ht] at he
      exact bad ⟨j,he.symm⟩
  have hle : a (i+1) ≤ a i+g :=
    h.least i _ (by simp [backward]; omega) ok
  omega

theorem backward_gaps (h : (backward p hp).Run a) (i : ℕ) :
    a (i+1)-a i ≤ p := by
  by_contra! bad
  obtain ⟨j,hj⟩ := backward_skipped h i (show 0 < (1:ℤ) by decide) (by omega)
  rw [mul_one] at hj
  have hji : j < i := h.inc.lt_iff_lt.mp (by omega)
  have hs := h.inc.monotone (show j+1 ≤ i by omega)
  let t := a (j+1)-a j
  have ht : 0 < t := by have := h.inc (show j < j+1 by omega); unfold t; omega
  have hle : t ≤ p-1 := by unfold t; omega
  obtain ⟨l,hl⟩ := backward_skipped h i (show 0 < 1+t by omega) (by omega)
  apply h.avoids j l
  rw [backward_value,hl,mul_add,mul_one]
  unfold t
  linarith

end Greedy.Unit

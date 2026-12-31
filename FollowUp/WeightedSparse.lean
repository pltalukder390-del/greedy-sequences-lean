module

public import FollowUp.WeightedTheorem

/-!
# Two endpoint rules with identical coefficients

Their spans may be arbitrarily long. Neither form dominates the
other coordinate by coordinate, but their suffix sums are ordered.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Thirds Finset

def endpoints (u v : ℤ) (hv : 0 < v) (d : ℕ) : Form where
  d := d
  c i := if i=0 then u else 0
  last := v
  last_ne := hv.ne'

variable {u v : ℤ} {d e : ℕ} {a : ℕ → ℤ}

theorem end_score (hv : 0 < v) (hd : 0 < d) (w : ℕ → ℤ) :
    score (endpoints u v hv d) w=u*w 0+v*w d := by
  simp [score,endpoints,ite_mul,hd]

theorem end_slope (hv : 0 < v) (hd : 0 < d) :
    (endpoints u v hv d).slope=u+v := by
  simpa [score,Form.slope] using end_score (u := u) hv hd (fun _ => 1)

theorem end_rule (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    Rule (endpoints u v hv d) := by
  refine ⟨hd,fun i _ => ?_,hv,?_⟩
  · simp only [endpoints]
    split <;> omega
  rw [end_slope hv hd]
  omega

theorem end_test (hu : 0 < u) (hv : 0 < v) (lt : u < v) (hd : 0 < d) (de : d < e)
    (first : 2*u < v*d) (next : 2*u < v*((e:ℤ)-d)) :
    Test (endpoints u v hv d) (endpoints u v hv e) := by
  have he := hd.trans de
  refine ⟨end_rule hu hv hd,end_rule hu hv he,hu,?_,?_,?_,?_⟩
  · rw [end_slope hv hd]
    change 2*u < u+v
    omega
  · rw [moment,end_score hv hd]
    change 2*u < u*↑(0:ℕ)+v*d
    simp only [Nat.cast_zero,mul_zero,zero_add]
    exact first
  · rw [origin,origin,end_score hv he,end_score hv hd]
    change 2*max u u < u*(↑(0:ℕ)+1)+v*(↑e+1)-(u*(↑(0:ℕ)+1)+v*(↑d+1))
    rw [max_self]
    linarith only [next]
  rw [mass_iff]
  intro w _ mw
  rw [end_score hv hd,end_score hv he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mw de.le) hv.le) _

theorem sparse (hu : 0 < u) (hv : 0 < v) (lt : u < v) (hd : 2 ≤ d) (de : d+2 ≤ e)
    (h : Run (endpoints u v hv d) (endpoints u v hv e) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  apply nonperiodic _ h
  apply end_test hu hv lt (by omega) (by omega)
  · have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ d by omega) hv.le
    linarith
  have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ ↑e-d by omega) hv.le
  linarith

end Greedy.Weighted

module

public import FollowUp.MixedThreshold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# An order-sensitive majorant for weighted gap sums
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

/-- Oldest coefficients enter first. Only the gain over the preceding
value is discounted by t. -/
def env (Q : Form) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => env Q t j + t*max ((pref Q j:ℝ)-env Q t j) 0

def weight (Q : Form) (m : ℕ) := ∑ j ∈ range m, max (pref Q j) 0

variable {Q : Form} {t e : ℝ} {a : ℕ → ℤ} {m l k : ℕ}

theorem env_nonneg (ht : 0≤t) (Q : Form) (m : ℕ) : 0≤env Q t m := by
  induction m with
  | zero => rw [env]
  | succ m ih => rw [env]; exact add_nonneg ih (mul_nonneg ht (le_max_right _ _))

theorem update {V c S b : ℝ} (he : 0≤e)
    (hv : 0≤V) (hb : 0≤b) (bound : b≤t*S+e) :
    V*(S-b)+c*b ≤ (V+t*max (c-V) 0)*S+max c 0*e := by
  have u := mul_le_mul_of_nonneg_right (le_max_left (c-V) 0) hb
  have v := mul_le_mul_of_nonneg_left bound (le_max_right (c-V) 0)
  have w := mul_le_mul_of_nonneg_right
    (max_le_max (sub_le_self c hv) (le_refl (0:ℝ))) he
  linarith

/-- If each prior gap is at most t times its distance back to a common
anchor, up to e, then the full weighted sum satisfies this bound. -/
theorem load (ht : 0≤t) (he : 0≤e) (inc : StrictMono a)
    (small : ∀ j<m,
      (diff a (k+j):ℝ) ≤ t*((a (k+j+1):ℝ)-a l)+e) :
    (loadSum Q a k m:ℝ) ≤ env Q t m*((a (k+m):ℝ)-a l)+(weight Q m:ℝ)*e := by
  induction m with
  | zero => simp [env,loadSum,weight]
  | succ m ih =>
    have old := ih (fun j hj => small j (by omega))
    have gap : (0:ℝ)≤diff a (k+m) := by
      exact_mod_cast (sub_nonneg.mpr (inc.monotone (show k+m≤k+m+1 by omega)))
    have u := update (c:=(pref Q m:ℝ)) he (env_nonneg ht Q m) gap
      (small m (by omega))
    have eq : ((a (k+m+1):ℝ)-a l)-(diff a (k+m):ℝ)=(a (k+m):ℝ)-a l := by
      unfold diff
      push_cast
      ring
    rw [eq] at u
    have v : loadSum Q a k (m+1) =
        loadSum Q a k m+pref Q m*diff a (k+m) := sum_range_succ _ _
    have w : weight Q (m+1)=weight Q m+max (pref Q m) 0 := sum_range_succ _ _
    rw [v,w,env,show k+(m+1)=k+m+1 by omega]
    push_cast
    linarith

end Greedy.Mixed.Ordered

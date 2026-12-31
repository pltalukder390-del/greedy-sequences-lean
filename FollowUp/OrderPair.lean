module

public import FollowUp.OrderCompare
public import FollowUp.OrderSingle

/-!
# Two orders of a fixed multiset of prefix sums
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

/-- The first three prefix sums are -p, u, v. -/
def exampleForm (p u v : ℤ) : Form where
  d := 4
  c := fun
    | 0 => -p
    | 1 => p+u
    | 2 => v-u
    | _ => -2-v
  last := 3
  last_ne := by decide

variable {p : ℤ} {t : ℝ} {F : Form}

theorem unit (p u v : ℤ) : (exampleForm p u v).slope = 1 := by
  simp [Form.slope,exampleForm,sum_range_succ]

theorem excess_value (hp : 0≤p) :
    excess (exampleForm p 6 3) 3=7 ∧ mass (exampleForm p 6 3)=9 := by
  norm_num [excess,mass,pref,exampleForm,sum_range_succ]
  omega

theorem formula (hp : 0≤p) (u v : ℤ) (hu : 0≤u) (t : ℝ) :
    margin (exampleForm p u v) t =
      3*t+(1-t)-(t*u+t*max ((v:ℝ)-t*u) 0)*(1-t) := by
  have hn : -(p:ℝ)≤0 := by exact_mod_cast (show -p≤0 by omega)
  have hz : (0:ℝ)≤u := by exact_mod_cast hu
  norm_num [margin,env,exampleForm,pref,sum_range_succ,max_eq_right hn,max_eq_left hz]

theorem cubic (hu : t≤1/2) :
    (1:ℝ)≤26*(1-7*t+15*t^2-6*t^3) := by
  rcases le_total t (3/8) with low|high
  · linarith [sq_nonneg (51*t-14),mul_nonneg (sq_nonneg t) (sub_nonneg.mpr low)]
  have a : 0≤12*t-5/2 := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr high) a,
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)]

theorem success (hp : 0≤p) : Criterion (exampleForm p 6 3) 26 := by
  refine ⟨by decide,?_⟩
  intro t _ _
  rw [formula hp _ _ (by decide)]
  norm_num
  rcases le_total t (1/2) with small|big
  · rw [max_eq_left (by linarith)]
    linarith [cubic small]
  rw [max_eq_right (by linarith)]
  linarith [sq_nonneg (3*t-1)]

theorem failure (hp : 0≤p) :
    margin (exampleForm p 3 6) (1/3) = -1/9 := by
  rw [formula hp _ _ (by decide)]
  norm_num

theorem family (hp : 0<p) (fp : Positive F) :
    (∃! a, (exampleForm p 6 3).Run a ∧ PeriodicGaps a) ∧
    (∃! a, Run F (exampleForm p 6 3) a) ∧
    ∃ G : ℤ, ∀ a, Run F (exampleForm p 6 3) a → ∀ i, diff a i≤G :=
  ⟨complete (unit _ _ _) (by simp [exampleForm]) (by simp [exampleForm]) (success hp.le),
    joint fp (unit _ _ _) (by simp [exampleForm]) (by simp [exampleForm]) (success hp.le)⟩

end Greedy.Mixed.Ordered

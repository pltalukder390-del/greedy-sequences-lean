module

public import FollowUp.StrideGreedy
public import Conjectures.Unit.Bounded

/-!
# The cubic and its limits for four coefficients
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

/-- Four entries with prefix sums -p, c, -2 and final coefficient three. -/
def four (p c : ℤ) : Form where
  d := 3
  c := fun
    | 0 => -p
    | 1 => p+c
    | _ => -2-c
  last := 3
  last_ne := by decide

variable {p c : ℤ} {b m : ℕ}

theorem four_unit (p c : ℤ) : (four p c).slope=1 := by
  simp [four,Form.slope,sum_range_succ]

theorem four_focus (hp : 0≤p) (hb : 0<b) :
    Focus (four p ((b:ℤ)+1)) 1 b := by
  refine ⟨by decide,by simp [four],hb,?_,?_⟩
  · simp [coef,four,pref,sum_range_succ]
  intro j hj ne
  by_cases low : j<3
  · rw [show j=2 by omega]
    simp [coef,four,pref]
    omega
  simp [coef,four,low]

theorem four_value (p c : ℤ) (t : ℝ) :
    poly (four p c) 1 1 t = (1+(p:ℝ))*t^2 := by
  simp [poly,fee,coef,four,pref]

theorem cubic (p : ℤ) (b : ℕ) (t : ℝ) :
    profile (four p ((b:ℤ)+1)) 1 b t =
      3-(3+(b:ℝ))*t+(1+(b:ℝ)+p)*t^2-(p:ℝ)*t^3 := by
  norm_num [profile,reduced,poly,fee,coef,four,pref,sum_range_succ]
  ring

theorem one_fee (hb : 0<b) (sos : (b:ℤ)^2≤8*(1+p)) :
    Certificate (four p ((b:ℤ)+1)) 1 b 1 b := by
  refine ⟨hb,?_⟩
  intro q _
  have pos : (0:ℝ)<b := by exact_mod_cast hb
  let t := (q:ℝ)/b
  have h : (b:ℝ)^2≤8*(1+(p:ℝ)) := by exact_mod_cast sos
  have eq : (b:ℝ)*(((q:ℝ)+1)/b) = b*t+1 := by
    unfold t
    rw [mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  rw [eq,four_value]
  change (b:ℝ)*t+1≤((3:ℤ):ℝ)+(1+p)*t^2
  push_cast
  linarith [sq_nonneg ((b:ℝ)*t-4),mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem example_limit :
    (¬Pass (four 3 12) 1 11) ∧
    (∃ t : ℝ, 0<t ∧ t<1 ∧ Model (four 3 12) 1 11 (fun j => t^j)) ∧
    ∃! a, (four 3 12).Run a ∧ PeriodicGaps a := by
  have f : Focus (four 3 12) 1 11 := four_focus (by decide) (by decide)
  have bad : ¬Pass (four 3 12) 1 11 := by
    intro h
    have v := h (1/2) (by norm_num) (by norm_num)
    have e : profile (four 3 12) 1 11 (1/2) = -(5/8) := by
      have u := cubic 3 11 (1/2)
      norm_num at u
      exact u
    linarith
  refine ⟨bad,geometric f (by decide) bad,?_⟩
  obtain ⟨a,r,_⟩ := unique_survival (Q:=four 3 12) all_room (by decide)
  have run := (reduction (by decide : 0<(four 3 12).d)).mpr r
  have div : (four 3 12).ResidueCondition := by
    refine ⟨2,by decide,?_⟩
    intro j hj ne
    change j<3 at hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide
  exact ⟨a,⟨run,(Form.unit_periodic run (four_unit _ _) (.inl div)).2⟩,
    fun _ v => v.1.unique run⟩

end Greedy.Mixed.Stride

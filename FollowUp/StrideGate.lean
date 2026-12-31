module

public import FollowUp.StrideCubic
public import FollowUp.StrideResult

/-!
# A fixed-size arithmetic test for the four-entry case
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def gateZ (D W u : ℤ) : Prop :=
  D≤0 ∨ (u≤0 ∧ D≤u^2) ∨ (0<W ∧ 4*D^3<W^2)

def accepts (z p b : ℤ) : Prop :=
  let a := 1+b+p
  gateZ (a^2-3*p*(z+b)) (27*p^2*z-9*p*a*(z+b)+2*a^3) (3*p-a)

instance (z p b : ℤ) : Decidable (accepts z p b) := by
  unfold accepts gateZ
  infer_instance

theorem coe_gate (D W u : ℤ) : gate D W u ↔ gateZ D W u := by
  unfold gate gateZ
  norm_cast

theorem accepts_iff {z p b : ℤ} (hz : 0<z) (hp : 0<p) (hb : 0≤b) :
    accepts z p b ↔ ∀ t : ℝ, 0≤t → t≤1 → 0<tri z p b t := by
  rw [tri_pos (by exact_mod_cast hz) (by exact_mod_cast hp) (by exact_mod_cast hb)]
  unfold accepts
  dsimp only
  rw [← coe_gate]
  unfold disc mid C
  push_cast
  rfl

variable {Q : Form} {N : ℕ}

/-- For lag three the profile is cubic and the test is a fixed list of integer comparisons. -/
theorem as_cubic (d : Q.d=3) (t : ℝ) :
    profile Q 1 N t=tri Q.last (-(coef Q 2:ℝ)) N t := by
  have a : coef Q 3=0 := by simp [coef,d]
  have b : coef Q 4=0 := by simp [coef,d]
  norm_num [profile,reduced,poly,fee,d,sum_range_succ,a,b,tri]
  ring

theorem decide_four (d : Q.d=3) (z : 0<Q.last) (p : coef Q 2<0) :
    Pass Q 1 N ↔ accepts Q.last (-coef Q 2) N := by
  rw [accepts_iff z (by omega) (by omega)]
  unfold Pass
  simp only [as_cubic d,Int.cast_neg,Int.cast_natCast]

end Greedy.Mixed.Stride

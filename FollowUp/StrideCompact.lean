module

public import FollowUp.StridePoly
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# From strict positivity on the unit interval to an explicit finite test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def Pass (Q : Form) (s N : ℕ) : Prop :=
  ∀ t : ℝ, 0≤t → t≤1 → 0<profile Q s N t

variable {Q : Form} {s N T A : ℕ}

theorem continuous_profile (Q : Form) (s N : ℕ) : Continuous (profile Q s N) := by
  have hs : Continuous (poly Q s Q.d) := by
    unfold poly
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_id.pow (j+2))
  unfold profile reduced
  exact ((continuous_const.sub continuous_id).mul
    ((continuous_const.add hs).sub (continuous_const.mul continuous_id))).add
    (continuous_id.pow (Q.d+2))

theorem uniform (h : Pass Q s N) : ∃ D, PositiveProfile Q s N D := by
  obtain ⟨x,hx,best⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ)≤1 by norm_num))
    (continuous_profile Q s N).continuousOn
  have v := h x hx.1 hx.2
  obtain ⟨D,hd⟩ := exists_nat_gt (1/profile Q s N x)
  have dp : (0:ℝ)<D := (by positivity : 0<1/profile Q s N x).trans hd
  refine ⟨D,⟨?_,?_⟩⟩
  · exact_mod_cast dp
  intro t ht hu
  exact ((div_lt_iff₀ v).mp hd).le.trans
    (mul_le_mul_of_nonneg_left (best (show t∈Set.Icc (0:ℝ) 1 from ⟨ht,hu⟩)) dp.le)

theorem certificate_of_pass (f : Focus Q s N) (z : 0<Q.last) (h : Pass Q s N) :
    ∃ T A, Certificate Q s N T A := by
  obtain ⟨_,u⟩ := uniform h
  exact ⟨_,_,make f z u⟩

end Greedy.Mixed.Stride

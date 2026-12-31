module

public import FollowUp.WideConstant
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Nonconvergence on progressions of step divisible by thirteen
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

open Local Filter Topology

/-- The count is over indices 0,...,n−1. -/
noncomputable def average (f : ℕ → Bool) (n : ℕ) : ℝ := (total f 0 n:ℝ)/n

namespace Irregular
variable {f : ℕ → Bool}

theorem constantSum {A L : ℕ} {c : Bool} (h : ∀ i<L, f (A+i)=c) :
    total f 0 (A+L)=total f 0 A+L*c.toNat := by
  rw [split,zero_add]
  have q : total f A L=∑ _i ∈ range L, c.toNat := by
    apply sum_congr rfl
    intro i l
    rw [h i (mem_range.mp l)]
  simp [q]

theorem no_limit (g : Plateaux f) : ¬∃ x : ℝ, Tendsto (average f) atTop (𝓝 x) := by
  rintro ⟨x,h⟩
  obtain ⟨N,m⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp h (1/400000) (by norm_num))
  have close (n : ℕ) (l : N+1≤n) :
      (x-1/400000)*n<(total f 0 n:ℝ) ∧
      (total f 0 n:ℝ)<(x+1/400000)*n := by
    have p : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have t := m n (by omega)
    rw [Real.dist_eq,abs_lt] at t
    unfold average at t
    rw [←lt_div_iff₀ p,←div_lt_iff₀ p]
    constructor <;> linarith only [t]
  have near (c : Bool) : (c.toNat:ℝ)-1/3<x ∧ x<(c.toNat:ℝ)+1/3 := by
    obtain ⟨A,L,a,b,l,e⟩ := g c (N+1)
    have y := close A a
    have z := close (A+L) (by omega)
    rw [constantSum e] at z
    push_cast at z
    have u : (A:ℝ)≤50000*L := by exact_mod_cast l
    have v : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
    constructor <;> apply (mul_lt_mul_iff_left₀ v).mp <;> linarith only [y,z,u,v]
  have o := (near false).2
  have i := (near true).1
  norm_num at o i
  linarith only [o,i]

end Irregular

end Greedy.DyadicPair

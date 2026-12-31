module

public import FollowUp.RaysSwing
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Floor approximations to the scaling limit
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {x y : ℝ}

noncomputable def index (L : ℕ) (t : ℕ) (x : ℝ) : ℕ := ⌊(↑(10*L:ℕ):ℝ)^t*x⌋₊

noncomputable def sample (L : ℕ) (a : ℕ → ℤ) (x : ℝ) (t : ℕ) : ℝ :=
  (2/3:ℝ)^t * disc L a (index L t x)

noncomputable def profile (L : ℕ) (a : ℕ → ℤ) (x : ℝ) : ℝ :=
  limUnder atTop (sample L a x)

noncomputable def budget (L : ℕ) : ℝ := ((rate L+error (10*L) 2 (rate L):ℤ):ℝ)

theorem ratio_small (C : ℝ) {ε : ℝ} (p : 0<ε) :
    ∃ t : ℕ, (2/3:ℝ)^t*C<ε := by
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2:ℝ)/3<1)
  have w : Tendsto (fun i : ℕ => (2/3:ℝ)^i*C) atTop (𝓝 0) := by
    simpa using v.mul_const C
  exact (w.eventually_lt_const p).exists

theorem bracket_floor (L m t : ℕ) (p : 0≤x) :
    (10*L)^m*index L t x≤ index L (t+m) x ∧
    index L (t+m) x≤(10*L)^m*(index L t x+1) := by
  let v := (↑(10*L:ℕ):ℝ)^t*x
  let u := (↑(10*L:ℕ):ℝ)^m
  have vp : 0≤v := by unfold v; positivity
  have up : 0≤u := by unfold u; positivity
  have eq : index L (t+m) x=⌊u*v⌋₊ := by
    unfold index u v
    rw [Nat.add_comm t m,pow_add,mul_assoc]
  rw [eq]
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le vp) up
  have e := (Nat.floor_le (mul_nonneg up vp)).trans
    (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one v).le up)
  have g : (⌊u*v⌋₊ : ℝ) ≤ (↑((10*L)^m*(index L t x+1):ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    exact e
  exact_mod_cast g

theorem rescale {u v c : ℤ}
    (bound : |(2:ℤ)^m*u-3^m*v|≤3^m*c) :
    |(2/3:ℝ)^m*u-v|≤c := by
  have f : |(2:ℝ)^m*u-3^m*v|≤3^m*(c:ℝ) := by exact_mod_cast bound
  rw [div_pow,div_mul_eq_mul_div,div_sub' (by positivity),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<3^m)]
  apply (div_le_iff₀ (by positivity)).mpr
  rwa [mul_comm (c:ℝ)]

variable (r : Run (P L h) Q a)
include r

theorem sample_bound (p : 0≤x) (t m : ℕ) :
    |sample L a x (t+m)-sample L a x t|≤(2/3:ℝ)^t*budget L := by
  obtain ⟨lo,hi⟩ := bracket_floor L m t p
  have h' := (precise_law r).coarse m (index L t x) (index L (t+m) x) 1 lo hi
  rw [Nat.cast_one,one_mul] at h'
  have v := rescale h'
  unfold sample budget
  rw [pow_add,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(2/3)^t)]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end Greedy.Switch.Rays

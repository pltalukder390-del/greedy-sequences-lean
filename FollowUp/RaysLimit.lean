module

public import FollowUp.RaysReal

/-!
# Uniform convergence on the nonnegative half-line and exact scaling
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {x y : ℝ}

theorem shift_sample (L k t : ℕ) (a : ℕ → ℤ) (x : ℝ) :
    (2/3:ℝ)^k*sample L a ((↑(10*L:ℕ):ℝ)^k*x) t=sample L a x (t+k) := by
  unfold sample index
  rw [pow_add,pow_add,← mul_assoc _ _ x]
  ring

variable (r : Run (P L h) Q a)
include r

theorem converges (p : 0≤x) :
    Tendsto (sample L a x) atTop (𝓝 (profile L a x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε pos
  obtain ⟨t,lt⟩ := ratio_small (budget L) pos
  refine ⟨t,fun n le => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (sample_bound r p t m) lt

theorem uniform_error (p : 0≤x) (t : ℕ) :
    |profile L a x-sample L a x t|≤(2/3:ℝ)^t*budget L := by
  apply le_of_tendsto ((converges r p).sub_const (sample L a x t)).abs
  refine (eventually_ge_atTop t).mono (fun j e => ?_)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  exact sample_bound r p t m

theorem limit_scale (p : 0≤x) (k : ℕ) :
    (2/3:ℝ)^k*profile L a ((↑(10*L:ℕ):ℝ)^k*x)=profile L a x := by
  have v := (converges r (show 0≤(↑(10*L:ℕ):ℝ)^k*x by positivity)).const_mul ((2/3:ℝ)^k)
  have w := (converges r p).comp (tendsto_add_atTop_nat k)
  apply tendsto_nhds_unique v
  simpa only [Function.comp_def,shift_sample] using w

theorem at_floor (p : 0≤x) :
    |profile L a x-(disc L a ⌊x⌋₊:ℝ)|≤budget L := by
  simpa [sample,index] using uniform_error r p 0

theorem unit_upper (p : 0≤x) (xy : x≤y) (d : y≤x+1) :
    |profile L a y-profile L a x|≤2*budget L+100*L := by
  have l := Nat.floor_mono xy
  have u := Nat.floor_mono d
  rw [Nat.floor_add_one p] at u
  have gap : |disc L a ⌊y⌋₊-disc L a ⌊x⌋₊|≤100*(L:ℤ) := by
    rcases (show ⌊y⌋₊=⌊x⌋₊ ∨ ⌊y⌋₊=⌊x⌋₊+1 by omega) with e|e
    · rw [e,sub_self,abs_zero]; omega
    rw [e]; exact increment r _
  have g : |(disc L a ⌊y⌋₊:ℝ)-(disc L a ⌊x⌋₊:ℝ)|≤100*(L:ℝ) := by exact_mod_cast gap
  have b := abs_le.mp (at_floor r p)
  have c := abs_le.mp (at_floor r (p.trans xy))
  rw [abs_le] at g ⊢
  constructor <;> linarith only [b.1,b.2,c.1,c.2,g.1,g.2]

end Greedy.Switch.Rays

module

public import FollowUp.RaysLocal

/-!
# No finite right derivative, including at the origin
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {x y : ℝ}

theorem fine_grid (h : 5≤L) (k : ℕ) :
    mesh L k≤(2/3:ℝ)^k*(2/3:ℝ)^k := by
  have l : (50:ℝ)≤(↑(10*L:ℕ):ℝ) := by exact_mod_cast (show 50≤10*L by omega)
  unfold mesh
  rw [← one_div_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_iff₀ (by linarith only [l])).mpr (by linarith only [l])

theorem small_mesh (h : 5≤L) (M : ℝ) {δ : ℝ} (p : 0<δ) :
    ∃ k : ℕ, mesh L k<δ ∧ |M| * mesh L k<(2/3:ℝ)^k := by
  obtain ⟨k,e⟩ := ratio_small (|M|+1) (lt_min (by norm_num : (0:ℝ)<1) p)
  have v := lt_of_lt_of_le e (min_le_left _ _)
  have w := lt_of_lt_of_le e (min_le_right _ _)
  have b := fine_grid h k
  have z : 0<(2/3:ℝ)^k := by positivity
  have t := mul_nonneg z.le (abs_nonneg M)
  have u := mul_lt_mul_of_pos_left v z
  refine ⟨k,?_,?_⟩
  · have lt : (2/3:ℝ)^k<1 := by linarith only [t,v]
    have g := mul_lt_mul_of_pos_left lt z
    linarith only [w,g,t,b]
  have s := mul_le_mul_of_nonneg_left b (abs_nonneg M)
  have f := mul_pos z z
  linarith only [s,u,f]

variable (r : Run (P L h) Q a)
include r

theorem steep (p : 0≤x) (M : ℝ) {δ : ℝ} (pos : 0<δ) :
    ∃ y, x<y ∧ y-x<δ ∧ M< |(profile L a y-profile L a x)/(y-x)| := by
  obtain ⟨k,g,b⟩ := small_mesh h M pos
  obtain ⟨u,v,xu,hu,xv,hv,w⟩ := local_lower r p k
  have big : ∃ y, x≤y ∧ y-x≤mesh L k ∧ (2/3:ℝ)^k< |profile L a y-profile L a x| := by
    by_cases e : (2/3:ℝ)^k< |profile L a u-profile L a x|
    · exact ⟨u,xu,hu,e⟩
    refine ⟨v,xv,hv,?_⟩
    have t := (abs_le.mp (le_of_not_gt e)).2
    have z := neg_le_abs (profile L a v-profile L a x)
    have f : 0<(2/3:ℝ)^k := by positivity
    linarith only [t,w,z,f]
  obtain ⟨y,l,yh,lt⟩ := big
  have lt' : x<y := by
    rcases eq_or_lt_of_le l with d|d
    · rw [d,sub_self,abs_zero] at lt
      exact (not_lt_of_ge (by positivity) lt).elim
    exact d
  refine ⟨y,lt',lt_of_le_of_lt yh g,?_⟩
  rw [abs_div,abs_of_pos (sub_pos.mpr lt')]
  refine (le_abs_self M).trans_lt ((lt_div_iff₀ (sub_pos.mpr lt')).mpr ?_)
  exact (mul_le_mul_of_nonneg_left yh (abs_nonneg M)).trans_lt (b.trans lt)

theorem no_right_derivative (p : 0≤x) (c : ℝ) :
    ¬Tendsto (fun y => (profile L a y-profile L a x)/(y-x)) (𝓝[>] x) (𝓝 c) := by
  intro t
  obtain ⟨δ,q,f⟩ := Metric.tendsto_nhdsWithin_nhds.mp t 1 one_pos
  obtain ⟨y,l,d,w⟩ := steep r p (|c|+1) q
  have e := f (x:=y) l (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]; exact d)
  rw [Real.dist_eq] at e
  have g := abs_sub_le ((profile L a y-profile L a x)/(y-x)) c 0
  rw [sub_zero,sub_zero] at g
  linarith only [g,w,e]

end Greedy.Switch.Rays

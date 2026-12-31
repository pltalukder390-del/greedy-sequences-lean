module

public import FollowUp.StridePass

/-!
# The limiting inequalities on a progression of lags
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

/-- Normalized record at index zero. Earlier gaps are read from right to left.
These inequalities impose no rule on the locations of the actual old marks. -/
structure Model (Q : Form) (s N : ℕ) (x : ℕ → ℝ) : Prop where
  start : x 0=1
  bounds : ∀ i, 0<x i ∧ x i≤1
  force : ∀ i T : ℕ, (Q.last:ℝ)*x i+
    ∑ j ∈ range T, (fee Q s j:ℝ)*x (i+(j+2)) ≤ (N:ℝ)*x (i+1)

variable {Q : Form} {s N T A : ℕ} {x : ℕ → ℝ} {t : ℝ}

theorem iterate (ht : 0≤t) (bound : ∀ i, t*x i≤x (i+1)) (i j : ℕ) :
    t^j*x i≤x (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih ht).trans (bound _)

theorem model_rise (f : Focus Q s N) (m : Model Q s N x) (c : Certificate Q s N T A)
    (q : ℕ) (hq : q≤A+1) (i : ℕ) : ((q:ℝ)/A)*x i≤x (i+1) := by
  induction q generalizing i with
  | zero => simpa using (m.bounds (i+1)).1.le
  | succ q ih =>
    have aq : q≤A := by omega
    have weighted : poly Q s T ((q:ℝ)/A)*x i ≤
        ∑ j ∈ range T, (fee Q s j:ℝ)*x (i+(j+2)) := by
      rw [poly,sum_mul]
      refine sum_le_sum ?_
      intro j _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (iterate (by positivity) (ih (by omega)) i _)
        (by exact_mod_cast f.fee_nonneg j)
    have step := mul_le_mul_of_nonneg_right (c.bound q aq) (m.bounds i).1.le
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0<(N:ℝ) by exact_mod_cast f.gain)
    linarith [m.force i T]

theorem excludes (f : Focus Q s N) (c : Certificate Q s N T A) (m : Model Q s N x) :
    False := by
  have bound := model_rise f m c (A+1) le_rfl 0
  rw [Nat.cast_succ,m.start,mul_one] at bound
  have ar : 0<(A:ℝ) := by exact_mod_cast c.pos
  have h := (div_le_iff₀ ar).mp (bound.trans (m.bounds _).2)
  linarith

theorem geometric (f : Focus Q s N) (z : 0<Q.last) (fail : ¬Pass Q s N) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ Model Q s N (fun k => r^k) := by
  unfold Pass at fail
  push Not at fail
  obtain ⟨r,hr,hu,bad⟩ := fail
  have rr : r<1 := by
    by_contra! h
    rw [le_antisymm hu h,profile] at bad
    norm_num at bad
  have red (j : ℕ) : reduced Q s N j r≤0 := by
    have le : poly Q s j r≤poly Q s (Q.d+j) r := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro u _ _
      exact mul_nonneg (by exact_mod_cast f.fee_nonneg u) (pow_nonneg hr _)
    have v := tails f (show Q.d≤Q.d+j by omega) r
    have b : reduced Q s N (Q.d+j) r≤0 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr rr)
      linarith [pow_nonneg hr (Q.d+j+2)]
    unfold reduced at *
    linarith
  have r0 : 0<r := by
    have v := red 0
    have u : 0<(Q.last:ℝ) := by exact_mod_cast z
    have nr : 0<(N:ℝ) := by exact_mod_cast f.gain
    rw [reduced] at v
    exact pos_of_mul_pos_right (by linarith [poly_nn f 0 hr] : 0<(N:ℝ)*r) nr.le
  refine ⟨r,r0,rr,⟨pow_zero _,fun k => ⟨pow_pos r0 _,pow_le_one₀ hr hu⟩,?_⟩⟩
  intro i T
  have b := mul_nonpos_of_nonpos_of_nonneg (red T) (pow_nonneg hr i)
  have eq : (∑ j ∈ range T, (fee Q s j:ℝ)*r^(i+(j+2)))=poly Q s T r*r^i := by
    rw [poly,sum_mul]
    refine sum_congr rfl ?_
    intro j _
    rw [pow_add]
    ring
  change (Q.last:ℝ)*r^i+_ ≤ (N:ℝ)*r^(i+1)
  rw [eq,pow_succ]
  unfold reduced at b
  linarith

theorem exact_model (f : Focus Q s N) (z : 0<Q.last) :
    Pass Q s N ↔ ¬∃ x, Model Q s N x := by
  constructor
  · rintro pass ⟨x,m⟩
    obtain ⟨_,_,c⟩ := certificate_of_pass f z pass
    exact excludes f c m
  intro no
  by_contra fail
  obtain ⟨_,_,_,m⟩ := geometric f z fail
  exact no ⟨_,m⟩

end Greedy.Mixed.Stride

module

public import FollowUp.SpliceOffsets

/-!
# The full interval of subsequential limits
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter Topology

noncomputable def normalized (D : Set ℕ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  partialMass D j / W j

variable {W : ℕ → ℝ} {P : Finset ℕ} {D : Set ℕ} {X : ℕ → ℕ → ℕ}
  {x : ℕ → ℕ} {c b : ℝ}

theorem choose_slope (hb : b ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (p : 0 < ε) :
    ∃ q : Slope, b-ε < (q.val:ℝ) ∧ (q.val:ℝ) < b+ε/2 := by
  obtain ⟨l,u⟩ := hb
  have h : max 0 (b-ε) < min 1 (b+ε/2) :=
    max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨q,a,d⟩ := exists_rat_btwn h
  exact ⟨⟨q,(max_lt_iff.mp a).1,(lt_min_iff.mp d).1⟩,
    (max_lt_iff.mp a).2,(lt_min_iff.mp d).2⟩

theorem Offsets.normalized_cluster (o : Offsets D W X) (w : Envelope W)
    (h : ∀ i, Tendsto (X i) atTop atTop) (i : ℕ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    MapClusterPt b atTop (fun k => normalized D W (X i k)) := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε,p,sub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨q,l,u⟩ := choose_slope hb p
  have large := (w.grows.comp (h i)).eventually (eventually_gt_atTop (1/(ε/2)))
  apply ((o i q 0).and_eventually large).mono
  intro k hk
  obtain ⟨⟨lo,hi,_⟩,big⟩ := hk
  simp only [Rat.cast_zero,add_zero] at lo hi
  change 1/(ε/2) < W (X i k) at big
  have d : 0 < W (X i k) := lt_trans (by positivity) big
  have small := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp big
  have le : Real.exp (-(3*((q.val:ℝ)*W (X i k)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by norm_num) (mul_nonneg q.property.1.le d.le)))
  have a : (q.val:ℝ) ≤ normalized D W (X i k) := (le_div_iff₀ d).mpr lo
  have z : normalized D W (X i k) < (q.val:ℝ) + ε/2 := by
    apply (div_lt_iff₀ d).mpr
    linarith only [hi,le,small]
  apply sub
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith only [a,z,l,u]

theorem cluster_bound (w : Envelope W)
    (margin : Tendsto (fun j => W j - partialMass D j) atTop atTop)
    (hx : Tendsto x atTop atTop) (hit : MapClusterPt b atTop (fun k => normalized D W (x k))) :
    b ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ψ,hψ,hb⟩ := hit.tendsto_subseq
  apply isClosed_Icc.mem_of_tendsto hb
  have high := hx.comp hψ.tendsto_atTop
  filter_upwards [(w.grows.comp high).eventually (eventually_gt_atTop 0),
    (margin.comp high).eventually (eventually_ge_atTop 0)] with k hp hv
  change 0 < W (x (ψ k)) at hp
  change 0 ≤ W (x (ψ k)) - partialMass D (x (ψ k)) at hv
  exact ⟨div_nonneg (recSum_nonneg _) hp.le,(div_le_one hp).mpr (sub_nonneg.mp hv)⟩

theorem envelope_clusters (w : Envelope W) (p : Seed P)
    (h : ∀ i, Tendsto (X i) atTop atTop) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      Tendsto (fun j => W j - partialMass (Set.range a) j) atTop atTop ∧
      (∀ i b, MapClusterPt b atTop (fun k => normalized (Set.range a) W (X i k)) ↔
        b ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ (i : ℕ) (q : Slope) (b : ℝ), MapClusterPt b atTop (fun k =>
        partialMass (Set.range a) (X i k) - (q.val:ℝ) * W (X i k)) := by
  obtain ⟨a,v,e,g,m,o⟩ := all_offsets w p h
  exact ⟨a,v,e,g,m,fun i _ => ⟨cluster_bound w m (h i),o.normalized_cluster w h i⟩,
    o.cluster w h⟩

end Greedy.Splice

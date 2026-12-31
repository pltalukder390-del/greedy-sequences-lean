module

public import FollowUp.SpliceScale

/-!
# Prescribing the exact cluster interval relative to the finite maximum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter Topology

variable {W : ℕ → ℝ} {P : Finset ℕ} {D : Set ℕ} {X : ℕ → ℕ → ℕ}
  {x : ℕ → ℕ} {c b : ℝ}

theorem scale_cluster (w : Envelope W)
    (margin : Tendsto (fun j => W j - partialMass D j) atTop atTop)
    (hx : Tendsto x atTop atTop)
    (h : ∀ z, MapClusterPt z atTop (fun k => normalized D W (x k)) ↔
      z ∈ Set.Icc (0:ℝ) 1)
    (lim : Tendsto (fun j => W j / peak j) atTop (𝓝 c)) (p : 0 ≤ c) :
    MapClusterPt b atTop (fun k => ratio D (x k)) ↔ b ∈ Set.Icc (0:ℝ) c := by
  constructor
  · intro hit
    obtain ⟨ψ,hy,u⟩ := hit.tendsto_subseq
    have top := hx.comp hy.tendsto_atTop
    constructor
    · apply ge_of_tendsto u
      exact Eventually.of_forall fun _ => div_nonneg (recSum_nonneg _) (peak_nonneg _)
    · apply le_of_tendsto_of_tendsto u (lim.comp top)
      filter_upwards [(margin.comp top).eventually (eventually_ge_atTop 0)] with k m
      exact div_le_div_of_nonneg_right (sub_nonneg.mp m) (peak_nonneg _)
  intro hb
  have ex : ∃ z ∈ Set.Icc (0:ℝ) 1, z*c = b := by
    obtain ⟨l,r⟩ := hb
    rcases p.eq_or_lt with eq|lt
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [l,r,eq]⟩
    exact ⟨b/c,⟨div_nonneg l p,(div_le_one lt).mpr r⟩,div_mul_cancel₀ b lt.ne'⟩
  obtain ⟨z,hz,e⟩ := ex
  obtain ⟨ψ,hy,u⟩ := ((h z).mpr hz).tendsto_subseq
  have top := hx.comp hy.tendsto_atTop
  have v := u.mul (lim.comp top)
  rw [e] at v
  apply MapClusterPt.of_comp hy.tendsto_atTop
  apply Tendsto.mapClusterPt
  apply v.congr'
  filter_upwards [(w.grows.comp top).eventually (eventually_gt_atTop 0)] with k pos
  change 0 < W (x (ψ k)) at pos
  change partialMass D (x (ψ k)) / W (x (ψ k)) * (W (x (ψ k)) / peak (x (ψ k))) =
    partialMass D (x (ψ k)) / peak (x (ψ k))
  rw [← mul_div_assoc,div_mul_cancel₀ _ pos.ne']

theorem exact_clusters (p : Seed P) (h : ∀ i, Tendsto (X i) atTop atTop)
    (lo : 0 ≤ c) (hi : c ≤ 1/3) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      ∀ i b, MapClusterPt b atTop (fun k => ratio (Set.range a) (X i k)) ↔
        b ∈ Set.Icc (0:ℝ) c := by
  obtain ⟨W,w,lim⟩ := scale_exists lo hi
  obtain ⟨a,v,e,g,m,hit,_⟩ := envelope_clusters w p h
  exact ⟨a,v,e,g,fun i _ => scale_cluster w m (h i) (hit i) lim lo⟩

theorem positive_clusters (p : Seed P) (h : ∀ i, Tendsto (X i) atTop atTop)
    (lo : 0 < c) (hi : c ≤ 1/3) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      Tendsto (fun j => c * peak j - partialMass (Set.range a) j) atTop atTop ∧
      (∀ i b, MapClusterPt b atTop (fun k => ratio (Set.range a) (X i k)) ↔
        b ∈ Set.Icc (0:ℝ) c) ∧
      ∀ (i : ℕ) (q : Slope) (b : ℝ), MapClusterPt b atTop (fun k =>
        partialMass (Set.range a) (X i k) - (q.val:ℝ) * (c * peak (X i k))) := by
  have w := linear_envelope lo hi
  have lim : Tendsto (fun j => c * peak j / peak j) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [peak_top.eventually (eventually_gt_atTop 0)] with j hp
    exact (mul_div_cancel_right₀ c hp.ne').symm
  obtain ⟨a,v,e,g,m,hit,o⟩ := envelope_clusters w p h
  exact ⟨a,v,e,g,m,fun i _ => scale_cluster w m (h i) (hit i) lim lo.le,o⟩

end Greedy.Splice

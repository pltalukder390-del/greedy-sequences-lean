module

public import FollowUp.SpliceTrack

/-!
# Simultaneous approximation of all monotone interior curves at integer cutoffs
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter Topology

variable {D : Set ℕ} {W Y : ℕ → ℝ} {q b : ℝ}

theorem jump_one (D : Set ℕ) (n : ℕ) :
    partialMass D (n+1) ≤ partialMass D n + 1/((n:ℝ)+1) := by
  have sub : segment D (n+1) ⊆ segment D n ∪ {n+1} := by
    intro a ha
    rw [mem_union,mem_segment,mem_singleton]
    obtain ⟨p,d⟩ := mem_segment.mp ha
    exact or_iff_not_imp_right.mpr (fun h => ⟨by omega,d⟩)
  apply le_trans ((recSum_mono sub).trans (recSum_union _ _))
  simp [partialMass,recSum]

theorem first_crossing {u : ℕ → ℝ} {n m : ℕ} (l : n ≤ m) (a : u n < b) (h : b ≤ u m) :
    ∃ j ≥ n, u j < b ∧ b ≤ u (j+1) := by
  induction m, l using Nat.le_induction with
  | base => exact False.elim (a.not_ge h)
  | succ k l ih =>
    rcases le_or_gt b (u k) with e|e
    · exact ih e
    exact ⟨k,l,e,h⟩

theorem upwards (mono : Monotone Y)
    (low : ∃ᶠ n in atTop, partialMass D n - Y n < b)
    (high : ∃ᶠ n in atTop, b ≤ partialMass D n - Y n) :
    ∃ᶠ n in atTop, b ≤ partialMass D n - Y n ∧
      partialMass D n - Y n < b + 1/(n:ℝ) := by
  apply frequently_atTop.mpr
  intro t
  obtain ⟨n,hn,g⟩ := frequently_atTop.mp low t
  obtain ⟨m,hm,u⟩ := frequently_atTop.mp high n
  obtain ⟨j,hj,r,s⟩ := first_crossing (u:=fun k => partialMass D k - Y k) hm g u
  refine ⟨j+1,by omega,s,?_⟩
  push_cast
  linarith only [r,jump_one D j,mono (Nat.le_succ j)]

theorem curve_hits (w : Envelope W)
    (z : MapClusterPt 0 atTop (normalized D W))
    (o : MapClusterPt 1 atTop (normalized D W))
    (mono : Monotone Y) (p : 0 < q)
    (inside : ∀ᶠ n in atTop, q*W n ≤ Y n ∧ Y n ≤ (1-q)*W n) (b : ℝ) :
    ∃ᶠ n in atTop, b ≤ partialMass D n - Y n ∧
      partialMass D n - Y n < b + 1/(n:ℝ) := by
  have t := w.grows.const_mul_atTop (show 0 < q/2 by positivity)
  have ev := inside.and ((w.grows.eventually (eventually_gt_atTop 0)).and
    ((t.eventually (eventually_gt_atTop (-b))).and (t.eventually (eventually_gt_atTop b))))
  apply upwards mono
  · have f := z.frequently (gt_mem_nhds (show (0:ℝ) < q/2 by positivity))
    apply (f.and_eventually ev).mono
    rintro n ⟨a,⟨l,_⟩,pos,lo,_⟩
    have h := (div_lt_iff₀ pos).mp a
    linarith only [lo,l,h]
  · have f := o.frequently (lt_mem_nhds (show 1-q/2 < 1 by linarith only [p]))
    apply (f.and_eventually ev).mono
    rintro n ⟨a,⟨_,l⟩,pos,_,hi⟩
    have h := (lt_div_iff₀ pos).mp a
    linarith only [hi,l,h]

theorem all_curves {P : Finset ℕ} (p : Seed P) (w : Envelope W)
    {X : ℕ → ℕ → ℕ} (h : ∀ i, Tendsto (X i) atTop atTop) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      Tendsto (fun j => W j - partialMass (Set.range a) j) atTop atTop ∧
      (∀ i b, MapClusterPt b atTop (fun k => normalized (Set.range a) W (X i k)) ↔
        b ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ (i : ℕ) (q : Slope) (b : ℝ), MapClusterPt b atTop (fun k =>
        partialMass (Set.range a) (X i k) - (q.val:ℝ)*W (X i k))) ∧
      ∀ Y : ℕ → ℝ, Monotone Y → ∀ q : ℝ, 0 < q →
        (∀ᶠ n in atTop, q*W n ≤ Y n ∧ Y n ≤ (1-q)*W n) →
        ∀ b : ℝ, ∃ᶠ n in atTop, b ≤ partialMass (Set.range a) n - Y n ∧
          partialMass (Set.range a) n - Y n < b + 1/(n:ℝ) := by
  obtain ⟨a,v,e,g,m,hit,off⟩ := envelope_clusters w p h
  have z : MapClusterPt 0 atTop (normalized (Set.range a) W) :=
    MapClusterPt.of_comp (h 0) ((hit 0 0).mpr ⟨le_rfl,zero_le_one⟩)
  have o : MapClusterPt 1 atTop (normalized (Set.range a) W) :=
    MapClusterPt.of_comp (h 0) ((hit 0 1).mpr ⟨zero_le_one,le_rfl⟩)
  exact ⟨a,v,e,g,m,hit,off,fun _ mono _ pos inside => curve_hits w z o mono pos inside⟩

end Greedy.Splice

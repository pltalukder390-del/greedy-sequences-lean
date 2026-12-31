module

public import FollowUp.SpliceFollow

/-!
# Every finite offset occurs as a limit at rational slopes
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter Topology

abbrev Slope := {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ) < 1}

def Offsets (D : Set ℕ) (W : ℕ → ℝ) (X : ℕ → ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (q : Slope) (b : ℚ), ∃ᶠ k in atTop,
    Precision (X i k) ((q.val:ℝ) * W (X i k) + b) (W (X i k)) (partialMass D (X i k))

variable {W : ℕ → ℝ} {P : Finset ℕ} {D : Set ℕ} {X : ℕ → ℕ → ℕ}

theorem offset_request (w : Envelope W) {x : ℕ → ℕ} (h : Tendsto x atTop atTop)
    (q : Slope) (b : ℚ) :
    Request W x (fun k => (q.val:ℝ) * W (x k) + b) (fun k => W (x k)) := by
  have z : Tendsto (fun k => W (x k)) atTop atTop := w.grows.comp h
  refine ⟨h,tendsto_atTop_add_const_right _ _ (z.const_mul_atTop q.property.1),?_,z⟩
  have s := tendsto_atTop_add_const_right _ (-(b:ℝ))
    (z.const_mul_atTop (sub_pos.mpr q.property.2))
  exact s.congr (fun k => by ring)

theorem all_offsets (w : Envelope W) (p : Seed P) (h : ∀ i, Tendsto (X i) atTop atTop) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      Tendsto (fun j => W j - partialMass (Set.range a) j) atTop atTop ∧
      Offsets (Set.range a) W X := by
  have : Nonempty Slope := ⟨⟨1/2,by norm_num⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × Slope × ℚ)
  have req (n : ℕ) := offset_request w (h (f n).1) (f n).2.1 (f n).2.2
  obtain ⟨a,v,s,g,m,hit⟩ := under_envelope w p req
  refine ⟨a,v,s,g,m,?_⟩
  intro i q b
  obtain ⟨n,he⟩ := hf (i,q,b)
  have t := hit n
  rw [he] at t
  exact t

theorem Offsets.cluster (o : Offsets D W X) (w : Envelope W)
    (h : ∀ i, Tendsto (X i) atTop atTop) (i : ℕ) (q : Slope) (b : ℝ) :
    MapClusterPt b atTop (fun k => partialMass D (X i k) - (q.val:ℝ) * W (X i k)) := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε,p,sub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨v,l,u⟩ := exists_rat_btwn (show b-ε < b by linarith)
  have high := (offset_request w (h i) q v).high
  have cut := high.eventually (eventually_ge_atTop (-(Real.log ε)/3))
  apply ((o i q v).and_eventually cut).mono
  intro k hk
  rcases hk with ⟨⟨lo,hi,_⟩,large⟩
  have jump : Real.exp (-(3*((q.val:ℝ) * W (X i k)+v))) ≤ ε :=
    (Real.le_log_iff_exp_le p).mp (by linarith only [large])
  apply sub
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith only [lo,hi,l,u,jump]

end Greedy.Splice

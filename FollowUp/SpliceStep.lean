module

public import FollowUp.SpliceGrowth

/-!
# A large reciprocal sum at any sufficiently late prescribed endpoint
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

structure Seed (P : Finset ℕ) : Prop extends Valid P where
  positive : 0 < total P

structure Extension (P C : Finset ℕ) : Prop where
  sub : P ⊆ C
  early : ∀ a ∈ C, a ≤ total P → a ∈ P

variable {P C D : Finset ℕ} {N : ℕ}

theorem Extension.trans (x : Extension P C) (y : Extension C D) : Extension P D :=
  ⟨x.sub.trans y.sub,fun a ha le => x.early a (y.early a ha (le.trans (total_mono x.sub))) le⟩

theorem seed_one : Seed {1} := ⟨valid_one,by simp [total]⟩

theorem step_at (v : Seed P) (hN : 4*(total P+2) ≤ N) :
    ∃ C, Seed C ∧ Extension P C ∧ C ⊆ Icc 1 N ∧
      peak N ≤ 3*recSum C + ((total P:ℝ)+5) := by
  let B := middle (total P) N
  have large : ∀ b ∈ B, total P+1 < b := fun b hb => (mem_Icc.mp (mem_inter.mp hb).1).1
  have free : ConsecutiveSumFree B := clip_free (best_spec N).2 _ _
  obtain ⟨C,st⟩ := splice v.toValid v.positive free large
  have sub : C ⊆ Icc 1 N := by
    have h : Below B (N/4+1) := fun b hb => Nat.lt_succ_of_le (mem_Icc.mp (mem_inter.mp hb).1).2
    have top := st.cap _ (by omega) h
    intro c hc
    have := top c hc
    exact mem_Icc.mpr ⟨st.valid.pos _ hc,by omega⟩
  have early : Extension P C := by
    refine ⟨st.old,?_⟩
    intro a ha le
    by_contra miss
    have := st.jump a ha miss
    omega
  have w := st.saved.mass (st.reserve_nonneg v.positive)
  refine ⟨C,⟨st.valid,v.positive.trans_le (total_mono st.old)⟩,early,sub,?_⟩
  have bound : peak N ≤ recSum B + ((total P:ℝ)+5) := middle_bound _ _
  linarith only [bound,w,recSum_nonneg P]

theorem step_eventually (v : Seed P) (r : ℝ) (hr : r < 1/3) :
    ∀ᶠ N in atTop, ∃ C, Seed C ∧ Extension P C ∧ C ⊆ Icc 1 N ∧
      recSum P+1 ≤ recSum C ∧ r*peak N ≤ recSum C := by
  have pos : 0 < 1-3*r := by linarith
  let k : ℝ := total P + 5
  filter_upwards [eventually_ge_atTop (4*(total P+2)),
    peak_top.eventually (eventually_ge_atTop (3*(recSum P+1)+k)),
    peak_top.eventually (eventually_ge_atTop (k/(1-3*r)))] with N top high small
  obtain ⟨C,vc,sub,cap,h⟩ := step_at v top
  have u : peak N ≤ 3*recSum C + k := h
  have l : k ≤ peak N*(1-3*r) := (div_le_iff₀ pos).mp small
  exact ⟨C,vc,sub,cap,by linarith only [u,high],by linarith only [u,l]⟩

theorem scheduled_step (v : Seed P) (X : ℕ → ℕ) (hx : Tendsto X atTop atTop)
    (m : ℕ) (r : ℝ) (hr : r < 1/3) :
    ∃ C, Seed C ∧ Extension P C ∧ recSum P+1 ≤ recSum C ∧
      ∃ k ≥ m, C ⊆ Icc 1 (X k) ∧ r*peak (X k) ≤ recSum C := by
  obtain ⟨k,hk,C,vc,sub,cap,gain,h⟩ :=
    ((eventually_ge_atTop m).and (hx.eventually (step_eventually v r hr))).exists
  exact ⟨C,vc,sub,gain,k,hk,cap,h⟩

end Greedy.Splice

module

public import FollowUp.SpliceSequence
public import Mathlib.Order.LiminfLimsup

/-!
# One infinite admissible sequence with large reciprocal sums along many cutoff sequences
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

noncomputable def ratio (D : Set ℕ) (N : ℕ) : ℝ := partialMass D N / peak N

theorem ratio_bounds {D : Set ℕ} (v : Admissible D) (N : ℕ) :
    0 ≤ ratio D N ∧ ratio D N ≤ 1 := by
  have pos : 0 ≤ partialMass D N := recSum_nonneg _
  have ht := peak_nonneg N
  unfold ratio
  refine ⟨div_nonneg pos ht,?_⟩
  rcases ht.eq_or_lt with z|lt
  · rw [← z,div_zero]
    norm_num
  · exact (div_le_one lt).mpr (mass_le_peak v N)

theorem Run.limsup {P : Finset ℕ} {X : ℕ → ℕ → ℕ} {A : ℕ → Finset ℕ}
    (r : Run P X A) (i : ℕ) :
    1/3 ≤ Filter.limsup (fun m => ratio (joined A) (X i m)) atTop := by
  have bot : ∀ᶠ m in atTop, 0 ≤ ratio (joined A) (X i m) :=
    Eventually.of_forall fun _ => (ratio_bounds r.admissible _).1
  have top : ∀ᶠ m in atTop, ratio (joined A) (X i m) ≤ 1 :=
    Eventually.of_forall fun _ => (ratio_bounds r.admissible _).2
  apply (le_limsup_iff (isBoundedUnder_of_eventually_ge bot).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le top)).mpr
  intro c hc
  exact frequently_atTop.mpr fun m => r.hit i m hc

theorem simultaneous {P : Finset ℕ} (v : Seed P) (X : ℕ → ℕ → ℕ)
    (hx : ∀ i, Tendsto (X i) atTop atTop) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      ∀ i, 1/3 ≤ Filter.limsup (fun m => ratio (Set.range a) (X i m)) atTop := by
  obtain ⟨A,r⟩ := run_exists v hx
  obtain ⟨a,valid,e⟩ := enumerate r.admissible r.infinite
  exact ⟨a,valid,by rw [e];exact r.start,fun i => by rw [e];exact r.limsup i⟩

theorem starts_at_one {a : ℕ → ℕ} (v : ListValid a)
    (s : segment (Set.range a) (total {1}) = {1}) : a 0 = 1 := by
  have h : 1 ∈ segment (Set.range a) (total {1}) := by rw [s];simp
  obtain ⟨i,hi⟩ := (mem_segment.mp h).2
  exact le_antisymm ((v.inc.monotone (Nat.zero_le i)).trans hi.le) (v.pos _)

theorem prescribed (X : ℕ → ℕ) (hx : Tendsto X atTop atTop) :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ i, 1 ≤ a i) ∧ StrictMono a ∧ SumOfConsecutiveFree a ∧
      1/3 ≤ Filter.limsup (fun m => partialMass (Set.range a) (X m) / peak (X m)) atTop := by
  obtain ⟨a,v,s,h⟩ := simultaneous seed_one (fun _ => X) (fun _ => hx)
  exact ⟨a,starts_at_one v s,v.pos,v.inc,v.free,h 0⟩

theorem frequent_fraction {P : Finset ℕ} (v : Seed P) (X : ℕ → ℕ)
    (hx : Tendsto X atTop atTop) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      ∀ c : ℝ, c < 1/3 → ∃ᶠ m in atTop, c < ratio (Set.range a) (X m) := by
  obtain ⟨A,r⟩ := run_exists (X:=fun _ => X) v (fun _ => hx)
  obtain ⟨a,valid,e⟩ := enumerate r.admissible r.infinite
  refine ⟨a,valid,by rw [e]; exact r.start,?_⟩
  rw [e]
  exact fun _ hc => frequently_atTop.mpr fun m => r.hit 0 m hc

/-- A single finite extension with exact cardinality and no additive harmonic loss. -/
theorem extend_finite {P B : Finset ℕ} (v : Valid P) (m : P.Nonempty)
    (h : ConsecutiveSumFree B) (above : ∀ b ∈ B, total P+1 < b) :
    ∃ C, Valid C ∧ P ⊆ C ∧ (∀ x ∈ C, x ∉ P → total P+1 < x) ∧
      C.card = P.card+B.card ∧ recSum P+recSum B/3 ≤ recSum C ∧
      (∀ N, total P+1 ≤ N → B ⊆ Icc 1 N → C ⊆ Icc 1 (3*N+1)) := by
  obtain ⟨x,hx⟩ := m
  have p := (v.pos x hx).trans_le (member_le_total hx)
  obtain ⟨C,st⟩ := splice v p h above
  refine ⟨C,st.valid,st.old,st.jump,st.size,st.saved.mass (st.reserve_nonneg p),?_⟩
  intro N le sub a ha
  have lim : Below B (N+1) := fun _ e => Nat.lt_succ_of_le (mem_Icc.mp (sub e)).2
  have hi := st.cap _ (by omega) lim a ha
  exact mem_Icc.mpr ⟨st.valid.pos _ ha,by omega⟩

end Greedy.Splice

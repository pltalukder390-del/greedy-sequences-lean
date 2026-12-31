module

public import FollowUp.SpliceEnvelope

/-!
# An infinite list below a prescribed upper function
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

structure Request (W : ℕ → ℝ) (X : ℕ → ℕ) (Y R : ℕ → ℝ) : Prop where
  grows : Tendsto X atTop atTop
  high : Tendsto Y atTop atTop
  space : Tendsto (fun k => W (X k) - Y k) atTop atTop
  precision : Tendsto R atTop atTop

structure Follows (W : ℕ → ℝ) (P : Finset ℕ) (U : ℕ → ℕ → ℕ) (V R : ℕ → ℕ → ℝ)
    (A : ℕ → Finset ℕ) : Prop extends Tower P A where
  guard : ∀ t, Guard W (A t) (A (t+1)) t
  sample : ∀ t, ∃ k ≥ t, let i := (Nat.unpair t).1
    U i k < total (A (t+1)) ∧ Precision (U i k) (V i k) (R i k) (part (A (t+1)) (U i k))

variable {W : ℕ → ℝ} {P : Finset ℕ} {A : ℕ → Finset ℕ}
  {U : ℕ → ℕ → ℕ} {V R : ℕ → ℕ → ℝ}

theorem follows_exists (w : Envelope W) (p : Seed P)
    (req : ∀ i, Request W (U i) (V i) (R i)) :
    ∃ A, Follows W P U V R A := by
  let State := {C : Finset ℕ // Seed C}
  have stage (t : ℕ) (s : State) : ∃ d : State, Extension s.val d.val ∧
      recSum s.val + 1 ≤ recSum d.val ∧ Guard W s.val d.val t ∧
      ∃ k ≥ t, let i := (Nat.unpair t).1
        U i k < total d.val ∧ Precision (U i k) (V i k) (R i k) (part d.val (U i k)) := by
    let q := req (Nat.unpair t).1
    obtain ⟨k,hk,lo,hi,room⟩ := ((eventually_ge_atTop t).and
      ((q.high.eventually (eventually_ge_atTop (recSum s.val+1))).and
      ((q.space.eventually (eventually_ge_atTop ((total s.val:ℝ) + recSum s.val + t + 7))).and
      (q.precision.eventually (eventually_ge_atTop (3*recSum s.val+12)))))).exists
    obtain ⟨D,v,e,gain,check,h⟩ := envelope_step w s.property lo hi room
    exact ⟨⟨D,v⟩,e,gain,check,k,hk,h⟩
  let seq : ℕ → State := Nat.rec ⟨P,p⟩ fun t s => (stage t s).choose
  exact ⟨fun t => (seq t).val,⟨rfl,fun t => (seq t).property,
    fun t => (stage t (seq t)).choose_spec.1,
    fun t => (stage t (seq t)).choose_spec.2.1⟩,
    fun t => (stage t (seq t)).choose_spec.2.2.1,
    fun t => (stage t (seq t)).choose_spec.2.2.2⟩


theorem Follows.often (r : Follows W P U V R A) (i : ℕ) :
    ∃ᶠ k in atTop, Precision (U i k) (V i k) (R i k) (partialMass (joined A) (U i k)) := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨k,hk,s⟩ := r.sample (Nat.pair i n)
  simp only [Nat.unpair_pair] at s
  refine ⟨k,(Nat.right_le_pair i n).trans hk,?_⟩
  rw [partialMass,r.fixed s.1.le]
  exact s.2

theorem Tower.mass_grows (r : Tower P A) : Tendsto (partialMass (joined A)) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨n,hn⟩ := exists_nat_ge b
  refine ⟨total (A n),fun j h => (hn.trans (r.growth n)).trans (recSum_mono ?_)⟩
  intro x hx
  exact mem_segment.mpr ⟨⟨(r.seed n).pos _ hx,(member_le_total hx).trans h⟩,n,hx⟩

theorem Follows.past (r : Follows W P U V R A) {m n : ℕ} (h : m ≤ n) (j : ℕ) :
    part (A n) j ≤ recSum (A m) ∨ part (A n) j + m ≤ W j := by
  induction n, h using Nat.le_induction with
  | base => exact Or.inl (part_le _ _)
  | succ n hn ih =>
    rcases r.guard n j with old|new
    · have sub : Icc 1 j ∩ A (n+1) ⊆ Icc 1 j ∩ A n :=
        fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,old hx⟩
      have le : part (A (n+1)) j ≤ part (A n) j := recSum_mono sub
      exact ih.imp (fun h => le.trans h) (fun h => le_trans (add_le_add_left le _) h)
    · exact Or.inr ((add_le_add_right (by exact_mod_cast hn : (m:ℝ) ≤ n) _).trans new)

theorem Follows.margin (r : Follows W P U V R A) (w : Envelope W) :
    Tendsto (fun j => W j - partialMass (joined A) j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨m,hm⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop m,
    w.grows.eventually (eventually_ge_atTop (recSum (A m) + b))] with j hj high
  rw [partialMass,r.fixed (r.size j)]
  change b ≤ W j - part (A j) j
  rcases r.past hj j with old|new
  · linarith only [old,high]
  · linarith only [new,hm]

theorem under_envelope (w : Envelope W) (p : Seed P)
    (req : ∀ i, Request W (U i) (V i) (R i)) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      Tendsto (fun j => W j - partialMass (Set.range a) j) atTop atTop ∧
      ∀ i, ∃ᶠ k in atTop, Precision (U i k) (V i k) (R i k)
        (partialMass (Set.range a) (U i k)) := by
  obtain ⟨A,r⟩ := follows_exists w p req
  obtain ⟨a,va,e⟩ := enumerate r.admissible r.infinite
  refine ⟨a,va,?_⟩
  rw [e]
  exact ⟨r.start,r.mass_grows,r.margin w,r.often⟩

end Greedy.Splice

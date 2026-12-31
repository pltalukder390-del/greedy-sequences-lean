module

public import FollowUp.SpliceStep

/-!
# Simultaneous selection for a countable family of cutoff sequences
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

noncomputable def mark (t : ℕ) : ℝ := 1/3 - 1/((t:ℝ)+1)

theorem mark_lt (t : ℕ) : mark t < 1/3 := sub_lt_self _ (by positivity)

theorem mark_late {r : ℝ} (hr : r < 1/3) : ∃ m : ℕ, ∀ t ≥ m, r < mark t := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(1/3-r))
  refine ⟨m,?_⟩
  intro t ht
  have h : (m:ℝ) ≤ t := by exact_mod_cast ht
  have e : 1/(t+1:ℝ) < 1/3-r := by
    apply (div_lt_comm₀ (by positivity) (by linarith)).mpr
    linarith
  unfold mark
  linarith

structure Tower (P : Finset ℕ) (A : ℕ → Finset ℕ) : Prop where
  initial : A 0 = P
  seed : ∀ t, Seed (A t)
  grows : ∀ t, Extension (A t) (A (t+1))
  gain : ∀ t, recSum (A t)+1 ≤ recSum (A (t+1))

structure Run (P : Finset ℕ) (X : ℕ → ℕ → ℕ) (A : ℕ → Finset ℕ) : Prop
    extends Tower P A where
  sample : ∀ t, ∃ k ≥ t, A (t+1) ⊆ Icc 1 (X (Nat.unpair t).1 k) ∧
    mark t * peak (X (Nat.unpair t).1 k) ≤ recSum (A (t+1))

variable {P : Finset ℕ} {X : ℕ → ℕ → ℕ} {A : ℕ → Finset ℕ}

theorem run_exists (v : Seed P) (hx : ∀ i, Tendsto (X i) atTop atTop) :
    ∃ A, Run P X A := by
  let State := {C : Finset ℕ // Seed C}
  have stage (t : ℕ) (s : State) : ∃ d : State, Extension s.val d.val ∧
      recSum s.val+1 ≤ recSum d.val ∧ ∃ k ≥ t, d.val ⊆ Icc 1 (X (Nat.unpair t).1 k) ∧
      mark t * peak (X (Nat.unpair t).1 k) ≤ recSum d.val := by
    obtain ⟨D,seed,h⟩ := scheduled_step s.property _ (hx (Nat.unpair t).1) t _ (mark_lt t)
    exact ⟨⟨D,seed⟩,h⟩
  let seq : ℕ → State := Nat.rec ⟨P,v⟩ fun t s => (stage t s).choose
  exact ⟨fun t => (seq t).val, ⟨rfl, fun t => (seq t).property,
    fun t => (stage t (seq t)).choose_spec.1,
    fun t => (stage t (seq t)).choose_spec.2.1⟩,
    fun t => (stage t (seq t)).choose_spec.2.2⟩

theorem Tower.extends_to (r : Tower P A) {m n : ℕ} (h : m ≤ n) : Extension (A m) (A n) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨Subset.rfl,fun _ hx _ => hx⟩
  | succ k _ ih => exact ih.trans (r.grows k)

theorem Tower.growth (r : Tower P A) (t : ℕ) : (t:ℝ) ≤ recSum (A t) := by
  induction t with
  | zero => simpa using recSum_nonneg (A 0)
  | succ t ih =>
    push_cast
    linarith only [ih,r.gain t]

theorem Tower.size (r : Tower P A) (t : ℕ) : t ≤ total (A t) := by
  have s : A t ⊆ Icc 1 (total (A t)) := by
    intro a ha
    exact mem_Icc.mpr ⟨(r.seed t).pos a ha,member_le_total ha⟩
  exact_mod_cast ((r.growth t).trans (recSum_mono s)).trans (recSum_head _)

end Greedy.Splice

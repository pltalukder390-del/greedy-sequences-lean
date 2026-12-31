module

public import FollowUp.SpliceRun

/-!
# The union of the finite extensions is an infinite admissible set
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

def joined (A : ℕ → Finset ℕ) : Set ℕ := {x | ∃ n, x ∈ A n}

noncomputable def segment (D : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (· ∈ D)

noncomputable def partialMass (D : Set ℕ) (N : ℕ) := recSum (segment D N)

def Admissible (D : Set ℕ) : Prop :=
  (∀ x ∈ D, 0 < x) ∧ ∀ N, ConsecutiveSumFree (segment D N)

variable {P : Finset ℕ} {X : ℕ → ℕ → ℕ} {A : ℕ → Finset ℕ} {D : Set ℕ} {t N x : ℕ}

theorem mem_segment : x ∈ segment D N ↔ (1 ≤ x ∧ x ≤ N) ∧ x ∈ D := by
  simp only [segment,mem_filter,mem_Icc]

theorem mass_le_peak (h : Admissible D) (N : ℕ) : partialMass D N ≤ peak N :=
  recSum_le_peak (fun _ hx => mem_Icc.mpr (mem_segment.mp hx).1) (h.2 N)

theorem Tower.positive (r : Tower P A) (hx : x ∈ joined A) : 0 < x := by
  obtain ⟨i,h⟩ := hx
  exact (r.seed i).pos x h

theorem Tower.locked (r : Tower P A) (hx : x ∈ joined A) (h : x ≤ total (A t)) :
    x ∈ A t := by
  obtain ⟨m,hm⟩ := hx
  rcases le_total m t with mt|tm
  · exact (r.extends_to mt).sub hm
  · exact (r.extends_to tm).early x hm h

theorem Tower.start (r : Tower P A) : segment (joined A) (total P) = P := by
  rw [← r.initial]
  ext x
  rw [mem_segment]
  exact ⟨fun h => r.locked h.2 h.1.2, fun h =>
    ⟨⟨(r.seed 0).pos x h,member_le_total h⟩,0,h⟩⟩

theorem Tower.admissible (r : Tower P A) : Admissible (joined A) := by
  refine ⟨fun _ => r.positive,?_⟩
  intro N
  have e : segment (joined A) N = Icc 1 N ∩ A N := by
    ext x
    rw [mem_segment,mem_inter,mem_Icc]
    exact ⟨fun h => ⟨h.1,r.locked h.2 (h.1.2.trans (r.size N))⟩,
      fun h => ⟨h.1,N,h.2⟩⟩
  rw [e]
  exact clip_free (r.seed N).free _ _

theorem Tower.infinite (r : Tower P A) : (joined A).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  by_contra! bad
  have sub : A (a+1) ⊆ Icc 1 a := by
    intro x hx
    exact mem_Icc.mpr ⟨(r.seed _).pos _ hx,bad x ⟨a+1,hx⟩⟩
  have m := (recSum_mono sub).trans (recSum_head _)
  have h := r.growth (a+1)
  push_cast at h
  linarith

theorem Run.hit (r : Run P X A) (i m : ℕ) {c : ℝ} (hc : c < 1/3) :
    ∃ k ≥ m, c < partialMass (joined A) (X i k) / peak (X i k) := by
  obtain ⟨s,hs⟩ := mark_late hc
  let t := Nat.pair i (s+m)
  have hw : s+m ≤ t := Nat.right_le_pair _ _
  have e : (Nat.unpair t).1 = i := by simp [t]
  obtain ⟨k,hk,sub,h⟩ := r.sample t
  rw [e] at sub h
  have incl : A (t+1) ⊆ segment (joined A) (X i k) := by
    intro x hx
    exact mem_segment.mpr ⟨mem_Icc.mp (sub hx),t+1,hx⟩
  have le : recSum (A (t+1)) ≤ partialMass (joined A) (X i k) := recSum_mono incl
  have pos : 0 < peak (X i k) := by
    have f := r.gain t
    have g := recSum_nonneg (A t)
    have p := mass_le_peak r.admissible (X i k)
    linarith only [le,f,g,p]
  refine ⟨k,by omega,(lt_div_iff₀ pos).mpr ?_⟩
  exact (mul_lt_mul_of_pos_right (hs t (by omega)) pos).trans_le (h.trans le)

end Greedy.Splice

module

public import FollowUp.EndpointSearch

/-!
# Finite traces of an admissible stream
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section
open scoped Classical

def trace (a : Stream) (x n : ℕ) := (Icc x n).filter a.has

variable {a : Stream} {x n i j : ℕ}

theorem trace_sub (a : Stream) (x n : ℕ) : trace a x n ⊆ Icc x n :=
  filter_subset _ _

theorem mem_trace : i ∈ trace a x n ↔ (x ≤ i ∧ i ≤ n) ∧ a.has i := by
  simp only [trace,mem_filter,mem_Icc]

theorem stream_block (hf : a.Free) (l : i < j) (r : j ≤ i+3) :
    ¬a.has (∑ b ∈ Icc i j, a b) := by
  rcases (show j=i+1 ∨ j=i+1+1 ∨ j=i+1+1+1 by omega) with e|e|e
  · subst j
    rw [sum_Icc_succ_top (by omega),Icc_self,sum_singleton,← a.pair]
    exact hf.short 2 (by decide) _
  · subst j
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Icc_self,sum_singleton]
    simpa only [Stream.triple] using hf.short 3 (by decide) i
  · subst j
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega),Icc_self,sum_singleton]
    exact hf.four i

theorem trace_free (hf : a.Free) (x n : ℕ) : ShortFree (trace a x n) := by
  intro l r lo hi
  let B := Icc l r ∩ trace a x n
  have ne : B.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) lo)
  have low := B.min'_mem ne
  have high := B.max'_mem ne
  obtain ⟨i,ei⟩ := (mem_trace.mp (mem_inter.mp low).2).2
  obtain ⟨j,ej⟩ := (mem_trace.mp (mem_inter.mp high).2).2
  have e : Icc l r ∩ trace a x n = (Icc i j).image a.val := by
    ext y
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (mem_trace.mp (mem_inter.mp h).2).2
      have t := B.min'_le y h
      have u := B.le_max' y h
      exact mem_image.mpr ⟨k,mem_Icc.mpr
        ⟨a.inc.le_iff_le.mp (ei.trans_le (t.trans_eq hk.symm)),
         a.inc.le_iff_le.mp (hk.trans_le (u.trans_eq ej.symm))⟩,hk⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      have t := ei.symm.trans_le (a.inc.monotone (mem_Icc.mp hk).1)
      have u := (a.inc.monotone (mem_Icc.mp hk).2).trans_eq ej
      obtain ⟨l₁,l₂⟩ := mem_inter.mp low
      obtain ⟨h₁,h₂⟩ := mem_inter.mp high
      exact mem_inter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp l₁).1.trans t,u.trans (mem_Icc.mp h₁).2⟩,mem_trace.mpr
        ⟨⟨(mem_trace.mp l₂).1.1.trans t,u.trans (mem_trace.mp h₂).1.2⟩,k,rfl⟩⟩
  rw [e,card_image_of_injective _ a.inc.injective,Nat.card_Icc] at lo hi
  rw [e,sum_image a.inc.injective.injOn]
  intro h
  exact stream_block (i := i) (j := j) hf (by omega) (by omega) (mem_trace.mp h).2

theorem trace_mass (a : Stream) (x n : ℕ) :
    ∑ i ∈ trace a x n, (i:ℝ)⁻¹ = mass a x n := rfl

end

end Greedy.Harmonic.EndPoint

module

public import FollowUp.SpliceGauge

/-!
# Stopping at the first crossing of a prescribed harmonic sum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

variable {P C : Finset ℕ} {N : ℕ} {z : ℝ}

theorem stop_at (vp : Seed P) (v : Seed C) (sub : C ⊆ Icc 1 N) (e : Extension P C)
    (lo : recSum P < z) (hi : z ≤ recSum C) :
    ∃ D x, Seed D ∧ Extension P D ∧ D ⊆ Icc 1 N ∧ D ⊆ Icc 1 x ∧ D ⊆ C ∧ x ∈ D ∧
      z ≤ recSum D ∧ recSum D < z + 1/(x:ℝ) := by
  induction C using Finset.induction_on_max with
  | empty =>
    have := v.positive
    simp [total] at this
  | insert x C lt ih =>
    have ht : total P < x := by
      by_contra! small
      have back : insert x C ⊆ P := by
        intro a ha
        apply e.early a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact small
        · exact (lt a ha).le.trans small
      exact lo.not_ge (hi.trans (recSum_mono back))
    by_cases c : z ≤ recSum C
    · have old : P ⊆ C := by
        intro a ha
        rcases mem_insert.mp (e.sub ha) with rfl | hm
        · exact False.elim (ht.not_ge (member_le_total ha))
        · exact hm
      have s := vp.positive
      obtain ⟨D,y,d,ex,r,q,incl,l⟩ := ih ⟨⟨fun _ ha => v.pos _ (mem_insert_of_mem ha),free_drop lt v.free⟩,
        s.trans_le (total_mono old)⟩ (fun _ ha => sub (mem_insert_of_mem ha))
        ⟨old,fun a ha => e.early a (mem_insert_of_mem ha)⟩ c
      exact ⟨D,y,d,ex,r,q,incl.trans (subset_insert _ _),l⟩
    refine ⟨insert x C,x,v,e,sub,?_,Subset.rfl,mem_insert_self _ _,hi,?_⟩
    · intro a ha
      refine mem_Icc.mpr ⟨v.pos a ha,?_⟩
      rcases mem_insert.mp ha with rfl|ha
      · exact le_rfl
      · exact (lt a ha).le
    · rw [recSum_insert lt,add_comm]
      exact add_lt_add_left (lt_of_not_ge c) _

theorem harmonic_log (x : ℕ) : recSum (Icc 1 x) ≤ 1+Real.log x := by
  induction x with
  | zero => simp [recSum]
  | succ n ih =>
    rw [recSum,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    by_cases h : n = 0
    · simp [h]
    have p : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have q := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div p.ne' (by positivity)] at q
    have e : (n:ℝ)/(n+1)-1 = -(1/(n+1:ℝ)) := by field_simp;ring
    rw [e] at q
    unfold recSum at ih
    push_cast
    linarith only [q,ih]

theorem mark_above (v : Seed C) (N : ℕ) :
    ∃ D, Seed D ∧ Extension C D ∧ N < total D ∧ Icc 1 N ∩ D = Icc 1 N ∩ C ∧
      recSum D ≤ recSum C + 1 := by
  let x := N + total C + 1
  have a : total C < x := by dsimp [x];omega
  have b : N < x := by dsimp [x];omega
  have ht : Below C x := fun _ ha => (member_le_total ha).trans_lt a
  have miss : ¬Hit C x := by
    rintro ⟨_,_,_,hv,h⟩
    have := hv.le
    omega
  have ic : C ⊆ insert x C := subset_insert x C
  refine ⟨insert x C,⟨v.toValid.grow ht (by omega) miss,v.positive.trans_le (total_mono ic)⟩,
    ⟨ic,?_⟩,b.trans_le (member_le_total (mem_insert_self _ _)),?_,?_⟩
  · intro y hy small
    exact (mem_insert.mp hy).resolve_left (by omega)
  · ext y
    rw [mem_inter,mem_inter,mem_insert,mem_Icc]
    constructor
    · exact fun h => ⟨h.1,h.2.resolve_left (by omega)⟩
    · exact fun h => ⟨h.1,Or.inr h.2⟩
  · rw [recSum_insert ht,add_comm]
    have e : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    exact add_le_add_right ((div_le_one (by linarith)).mpr e) _

theorem Tower.fixed {A : ℕ → Finset ℕ} (r : Tower P A) {N t : ℕ}
    (h : N ≤ total (A t)) : segment (joined A) N = Icc 1 N ∩ A t := by
  ext x
  rw [mem_segment,mem_inter,mem_Icc]
  exact ⟨fun u => ⟨u.1,r.locked u.2 (u.1.2.trans h)⟩,fun u => ⟨u.1,t,u.2⟩⟩

end Greedy.Splice

module

public import FollowUp.EndpointFamily

/-!
# All equality cases and a uniform gap on the remaining intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section
variable {a : Stream} {c : ℝ} {x n : ℕ}

theorem interval_gap (cert : Verified) (hf : a.Free) (hc : coefficient ≤ c)
    (px : 0 < x) (le : x ≤ n)
    (out : ¬(x=1 ∧ n=1)) (skip : ¬(x=1 ∧ n=2)) :
    mass a x n + 1/2500 ≤ c * Real.log ((n:ℝ)/x) + constant c := by
  obtain ⟨_,_,_,_,s⟩ := obligations cert
  have pos : (0:ℝ) < (n:ℝ)/x := by
    have := px.trans_le le
    positivity
  rcases le_or_gt 2 ((n:ℝ)/x) with long|short
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) long) (sub_nonneg.mpr hc)
    have g := outside cert hf px le skip
    have m : 3/2 - c * Real.log 2 ≤ constant c := le_max_right _ _
    unfold coefficient at h g
    linarith only [h,g,m,(logs s).two]
  · have lo : 1 ≤ (n:ℝ)/x := (one_le_div (by positivity)).mpr (by exact_mod_cast le)
    have mono := mul_le_mul_of_nonneg_right hc (Real.log_nonneg lo)
    have high := (Real.log_le_log pos short.le).trans (logs s).two
    have big : 2 ≤ x := by
      by_contra! p
      have e : x = 1 := by omega
      rw [e] at short
      norm_num at short
      omega
    have h : 1/(x:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast big)
    have m : 1 ≤ constant c := le_max_left _ _
    unfold coefficient at mono
    linarith only [m,h,high,mass_trivial a px le,mono]

theorem indicator_one (a : Stream) (i : ℕ) : indicator a i = 1 ↔ a.has i := by
  classical
  by_cases h : a.has i <;> simp [indicator,hit,h]

theorem first_iff (a : Stream) (c : ℝ) :
    mass a 1 1 = c * Real.log ((1:ℝ)/1) + constant c ↔
      a.has 1 ∧ 1/2 ≤ c * Real.log 2 := by
  rw [mass_eq,Icc_self,sum_singleton,← indicator_one]
  norm_num [constant]
  constructor
  · intro h
    have p : (1:ℝ) ≤ indicator a 1 := h.symm ▸ le_max_left _ _
    have q : 3/2 - c * Real.log 2 ≤ indicator a 1 := h.symm ▸ le_max_right _ _
    exact ⟨le_antisymm (indicator_range a 1).2 p,by linarith [(indicator_range a 1).2]⟩
  · rintro ⟨h,p⟩
    rw [max_eq_left (by linarith)]
    exact h

theorem pair_iff (a : Stream) (c : ℝ) :
    mass a 1 2 = c * Real.log ((2:ℝ)/1) + constant c ↔
      a.has 1 ∧ a.has 2 ∧ c * Real.log 2 ≤ 1/2 := by
  rw [mass_eq,sum_Icc_succ_top (by decide : 1 ≤ 1+1),Icc_self,sum_singleton,
    ← indicator_one,← indicator_one]
  norm_num [constant]
  have p : (1:ℝ) ≤ max 1 (3/2 - c * Real.log 2) := le_max_left _ _
  have q : 3/2 - c * Real.log 2 ≤ max 1 (3/2 - c * Real.log 2) := le_max_right _ _
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩ <;> linarith only [h,p,q,(indicator_range a 1).2,(indicator_range a 2).2]
  · rintro ⟨h,p,t⟩
    rw [max_eq_right (by linarith)]
    linarith

theorem equality_iff (cert : Verified) (hf : a.Free) (hc : coefficient ≤ c)
    (px : 0 < x) (le : x ≤ n) :
    mass a x n = c * Real.log ((n:ℝ)/x) + constant c ↔
      (x=1 ∧ n=1 ∧ a.has 1 ∧ 1/2 ≤ c * Real.log 2) ∨
      (x=1 ∧ n=2 ∧ a.has 1 ∧ a.has 2 ∧ c * Real.log 2 ≤ 1/2) := by
  by_cases out : x=1 ∧ n=1
  · obtain ⟨rfl,rfl⟩ := out
    simpa using first_iff a c
  by_cases skip : x=1 ∧ n=2
  · obtain ⟨rfl,rfl⟩ := skip
    simpa using pair_iff a c
  constructor
  · intro h
    have t := interval_gap cert hf hc px le out skip
    linarith only [t,h]
  · rintro (⟨p,q,_⟩|⟨p,q,_⟩)
    · exact (out ⟨p,q⟩).elim
    · exact (skip ⟨p,q⟩).elim

end

theorem finite_equality (cert : Verified) {A : Finset ℕ} (pos : ∀ y ∈ A, 0 < y)
    (free : ShortFree A) {c : ℝ} (hc : coefficient ≤ c) {x n : ℕ}
    (px : 0 < x) (le : x ≤ n) :
    (∑ i ∈ Icc x n ∩ A, (i:ℝ)⁻¹) = c * Real.log ((n:ℝ)/x) + constant c ↔
      (x=1 ∧ n=1 ∧ 1 ∈ A ∧ 1/2 ≤ c * Real.log 2) ∨
      (x=1 ∧ n=2 ∧ 1 ∈ A ∧ 2 ∈ A ∧ c * Real.log 2 ≤ 1/2) := by
  classical
  let N := max n 2
  have u : n ≤ N := le_max_left _ _
  have v : 2 ≤ N := le_max_right _ _
  have e : (Icc x n).filter (Tail.stream N pos).has = Icc x n ∩ A := by
    ext i
    rw [mem_filter,mem_inter]
    by_cases h : i ∈ Icc x n
    · rw [Tail.same N pos ((mem_Icc.mp h).2.trans u)]
    · simp [h]
  have g := equality_iff cert (Tail.free_stream N pos free) hc px le
  rwa [mass,e,Tail.same N pos (show 1 ≤ N by omega),Tail.same N pos v] at g

end Greedy.Harmonic.EndPoint

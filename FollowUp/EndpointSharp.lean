module

public import FollowUp.EndpointBudget
public import FollowUp.EndpointPair

/-!
# A sharp additive term on all intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section
variable {a : Stream} {x n : ℕ}

theorem split_mass (a : Stream) (hx : x ≤ 143) (hn : 144 ≤ n) :
    mass a x n = mass a x 143 + mass a 144 n := by
  rw [← wh_mass a 143]
  simp only [mass_eq,wh]
  have e : Icc x n = Icc x 143 ∪ Ioc 143 n := by
    ext i
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  rw [e,sum_union]
  exact disjoint_left.mpr fun i h g => ((mem_Ioc.mp g).1).not_ge (mem_Icc.mp h).2

theorem long_interval (cert : Verified) (hf : a.Free) (px : 0 < x) (le : x ≤ n)
    (hn : 144 ≤ n) :
    10000000000 * mass a x n ≤ 6146501964 * Real.log ((n:ℝ)/x) + 10650000000 := by
  obtain ⟨T,P,ok,r,test⟩ := obligations cert
  by_cases hx : x ≤ 143
  · have h := weighted_long ok r (logs test) hf (by decide : 143 ≤ 143) hn
    have a₀ := high_charge ok r hf (le_max_right x 72)
    have p := adjusted_estimate test hf px hx
    rw [split_mass a hx hn]
    have pn : 0 < n := by omega
    norm_num only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h
    rw [Real.log_div (by positivity) (by positivity)] at h p ⊢
    linarith only [p,a₀,h]
  · have h := weighted_long ok r (logs test) hf (x := x-1) (n := n) (by omega) (by omega)
    rw [Nat.sub_add_cancel px] at h
    have low : 0 ≤ wh (realVal ((Table.sheet T).g a)) (x-1) (2*(x-1)) := by
      apply sum_nonneg
      intro i _
      apply div_nonneg _ (Nat.cast_nonneg _)
      unfold realVal
      exact_mod_cast g_nonneg ok r hf i
    linarith only [h,low]

theorem outside (cert : Verified) (hf : a.Free) (px : 0 < x) (le : x ≤ n)
    (skip : ¬(x = 1 ∧ n = 2)) :
    mass a x n ≤ coefficient * Real.log ((n:ℝ)/x) + 1073/1000 := by
  unfold coefficient
  by_cases big : 144 ≤ n
  · linarith only [long_interval cert hf px le big]
  obtain ⟨_,_,_,_,t⟩ := obligations cert
  linarith only [small_estimate t hf px le (by omega) skip]

def optimum : ℝ := 3/2 - coefficient * Real.log 2

theorem strict_gap (cert : Verified) : (1073:ℝ)/1000 < optimum := by
  obtain ⟨_,_,_,_,h⟩ := obligations cert
  unfold optimum coefficient
  linarith only [(logs h).two]

theorem first_two (a : Stream) : mass a 1 2 ≤ 3/2 := by
  rw [mass_eq,sum_Icc_succ_top (by decide : 1 ≤ 1+1),Icc_self,sum_singleton]
  norm_num
  linarith only [(indicator_range a 1).2,(indicator_range a 2).2]

theorem sharp (cert : Verified) (hf : a.Free) (px : 0 < x) (le : x ≤ n) :
    mass a x n ≤ coefficient * Real.log ((n:ℝ)/x) + optimum := by
  by_cases e : x=1 ∧ n=2
  · obtain ⟨rfl,rfl⟩ := e
    norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one,optimum]
    linarith only [first_two a]
  exact (outside cert hf px le e).trans (add_le_add_right (strict_gap cert).le _)

theorem finite_sharp (cert : Verified) {A : Finset ℕ} (pos : ∀ y ∈ A, 0 < y)
    (free : ShortFree A) (px : 0 < x) (le : x ≤ n) :
    (∑ i ∈ Icc x n ∩ A, (i:ℝ)⁻¹) ≤ coefficient * Real.log ((n:ℝ)/x) + optimum := by
  classical
  have e : (Icc x n).filter (Tail.stream n pos).has = Icc x n ∩ A := by
    ext i
    rw [mem_filter,mem_inter]
    by_cases h : i ∈ Icc x n
    · rw [Tail.same n pos (mem_Icc.mp h).2]
    · simp [h]
  have g := sharp cert (Tail.free_stream n pos free) px le
  rwa [mass,e] at g


theorem attained :
    ∃ a : Stream, a.Free ∧ mass a 1 2 = coefficient * Real.log ((2:ℝ)/1) + optimum := by
  let A : Finset ℕ := {1,2}
  have p : ∀ y ∈ A, 0 < y := by unfold A; decide
  have f : ShortFree A := by
    intro l u h _
    have s : Icc l u ∩ A = A :=
      eq_of_subset_of_card_le inter_subset_right (by
        have e : A.card=2 := by unfold A; decide
        rwa [e])
    rw [s]
    norm_num [A]
  refine ⟨Tail.stream 2 p,Tail.free_stream 2 p f,?_⟩
  classical
  have e : trace (Tail.stream 2 p) 1 2 = A := by
    ext j
    rw [mem_trace]
    by_cases hj : j ≤ 2
    · rw [Tail.same 2 p hj]
      exact ⟨And.right,fun h => ⟨⟨p j h,hj⟩,h⟩⟩
    · simp [hj,A]
      omega
  rw [← trace_mass,e,optimum]
  norm_num [A]

theorem best_additive (cert : Verified) (b : ℝ) :
    (∀ a : Stream, a.Free → ∀ x n : ℕ, 0 < x → x ≤ n →
      mass a x n ≤ coefficient * Real.log ((n:ℝ)/x) + b) ↔ optimum ≤ b := by
  constructor
  · intro h
    obtain ⟨a,hf,m⟩ := attained
    have u := h a hf 1 2 (by decide) (by decide)
    rw [m,Nat.cast_ofNat,Nat.cast_one] at u
    exact le_of_add_le_add_left u
  · intro le a hf x n px h
    exact (sharp cert hf px h).trans (add_le_add_right le _)

end

end Greedy.Harmonic.EndPoint

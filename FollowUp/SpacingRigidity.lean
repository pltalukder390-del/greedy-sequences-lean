module

public import FollowUp.SpacingCost

/-!
# The support and consecutive blocks forced at every scale
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

variable {F : Form} {U L : List Form} {a : ℕ → ℤ} {x z : ℤ}

theorem only_grid (h : Admissible (U ++ F::L)) (inc : StrictMono a)
    (full : Filled (U ++ F::L) a x (x+scale (U ++ F::L)))
    (lo : x < z) (hi : z < x+scale (U ++ F::L)) (m : Output F a z) :
    ∃ i < 2^U.length, z = site x L i := by
  induction U generalizing x with
  | nil =>
    simp only [List.nil_append] at h full hi
    have e := (split_extreme h inc full).2.2.1 z lo hi
    exact ⟨0,by decide,by simpa [site] using e.mp m⟩
  | cons G U ih =>
    rw [List.cons_append] at h
    rw [List.cons_append] at full hi
    obtain ⟨l,r,_,no⟩ := split_extreme h inc full
    rw [Admissible] at h
    rw [scale_cons] at hi
    rw [List.length_cons,pow_succ]
    rcases lt_trichotomy z (x+scale (U ++ F::L)) with lt|eq|gt
    · obtain ⟨i,t,e⟩ := ih h.2.2 l lo lt
      exact ⟨i,by omega,e⟩
    · exact (no ⟨F,List.mem_append.mpr (.inr List.mem_cons_self),eq ▸ m⟩).elim
    obtain ⟨i,t,e⟩ := ih h.2.2 r gt (by omega)
    refine ⟨i+2^U.length,by omega,?_⟩
    rw [e,scale_append,scale_cons,site,site]
    unfold scale
    push_cast
    ring

theorem one_grid (h : Admissible (U ++ F::L)) (inc : StrictMono a)
    (full : Filled (U ++ F::L) a x (x+scale (U ++ F::L)))
    (lo : x < z) (hi : z < x+scale (U ++ F::L)) :
    Output F a z ↔ ∃! i : ℕ, i < 2^U.length ∧ z = site x L i := by
  constructor
  · intro m
    obtain ⟨i,t,e⟩ := only_grid h inc full lo hi m
    refine ⟨i,⟨t,e⟩,?_⟩
    rintro j ⟨_,u⟩
    have same := u.symm.trans e
    unfold site at same
    have := mul_right_cancel₀ (scale_pos L).ne' (add_left_cancel same)
    omega
  rintro ⟨i,⟨t,rfl⟩,_⟩
  exact grid h inc full t

theorem ceiling (h : Admissible (U ++ F::L)) (inc : StrictMono a)
    (full : Filled (U ++ F::L) a x (x+scale (U ++ F::L))) (more : 0 < U.length) :
    F.slope ≤ 2*scale L := by
  have t : Admissible (F::L) := h.drop
  rw [Admissible] at t
  have two : 1 < 2^U.length := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨k,w⟩ := forced_windows h inc full
  have e := Coincidence.stride t.1 inc (show k+0 < k+(0+1) by omega)
  rw [w 0 (by omega),w 1 two,site_succ] at e
  omega

theorem dense_support (h : Admissible (U ++ F::L)) (inc : StrictMono a)
    (full : Filled (U ++ F::L) a x (x+scale (U ++ F::L))) (eq : F.slope = 2*scale L) :
    ∃ k, ∀ i < 2^U.length,
      F.value a (k+i) = site x L i ∧
      a (k+i+F.d) = a (k+F.d)+i ∧
      ∀ j < F.d, 0 < F.c j → a (k+i+j) = a (k+j)+i := by
  obtain ⟨k,w⟩ := forced_windows h inc full
  have t : Admissible (F::L) := h.drop
  rw [Admissible] at t
  refine ⟨k,?_⟩
  intro i hi
  induction i with
  | zero => exact ⟨w 0 hi,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨e,l,s⟩ := ih (by omega)
    have u : F.value a (k+i+1) = F.value a (k+i) + F.slope := by
      rw [Nat.add_assoc,w (i+1) hi,e,eq,site_succ]
    obtain ⟨v,b⟩ := tight_step t.1 inc u
    refine ⟨w _ hi,?_,?_⟩
    · rw [← Nat.add_assoc,v,l]
      omega
    intro j lt c
    rw [← Nat.add_assoc k i 1,b j lt c,s j lt c]
    omega

end Greedy.Spacing

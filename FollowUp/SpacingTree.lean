module

public import FollowUp.SpacingBound

/-!
# Forced central mark and unique sources in every extremal interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z : ℤ}

theorem extremal_open (h : Admissible L) (inc : StrictMono a)
    (full : Filled L a x (x+scale L)) :
    ¬Marked L a x ∧ ¬Marked L a (x+scale L) := by
  constructor
  · intro bad
    have t : Filled L a (x-1) (x+scale L) := by
      intro v l u
      rcases eq_or_ne v x with rfl|ne
      · exact bad
      exact full v (by omega) u
    have := width h inc t
    omega
  intro bad
  have t : Filled L a x (x+scale L+1) := by
    intro v l u
    rcases eq_or_ne v (x+scale L) with rfl|ne
    · exact bad
    exact full v l (by omega)
  have := width h inc t
  omega

theorem midpoint (h : Admissible (F::L)) (inc : StrictMono a)
    (full : Filled (F::L) a x (x+scale (F::L))) :
    Output F a (x+scale L) := by
  rw [Admissible] at h
  obtain ⟨p,g,q⟩ := h
  rw [scale_cons] at full
  have u := scale_pos L
  have first : ∃ t, x < t ∧ t ≤ x+scale L ∧ Output F a t := by
    by_contra! none
    have b : Filled L a x (x+scale L+1) := by
      intro z l r
      exact (marked_cons.mp (full z l (by omega))).resolve_left (none z l (by omega))
    have := width q inc b
    omega
  obtain ⟨t,l,r,v⟩ := first
  by_cases eq : t = x + scale L
  · rwa [← eq]
  have b : Filled L a t (t+scale L+1) := by
    intro z lo hi
    apply (marked_cons.mp (full z (by omega) (by omega))).resolve_left
    intro w
    have := separation p inc v w lo
    omega
  have := width q inc b
  omega

theorem split_extreme (h : Admissible (F::L)) (inc : StrictMono a)
    (full : Filled (F::L) a x (x+scale (F::L))) :
    Filled L a x (x+scale L) ∧
    Filled L a (x+scale L) (x+scale L+scale L) ∧
    (∀ z, x < z → z < x+scale (F::L) →
      (Output F a z ↔ z = x+scale L)) ∧ ¬ Marked L a (x+scale L) := by
  have mid := midpoint h inc full
  rw [Admissible] at h
  obtain ⟨p,g,q⟩ := h
  rw [scale_cons] at full ⊢
  have d := scale_pos L
  have only (z : ℤ) (lo : x < z) (hi : z < x+2*scale L) :
      Output F a z ↔ z = x+scale L := by
    refine ⟨?_,fun e => e.symm ▸ mid⟩
    intro v
    rcases lt_trichotomy z (x+scale L) with l|e|u
    · have := separation p inc v mid l; omega
    · exact e
    have := separation p inc mid v u; omega
  have left : Filled L a x (x+scale L) := by
    intro z l u
    apply (marked_cons.mp (full z l (by omega))).resolve_left
    rw [only _ l (by omega)]
    omega
  refine ⟨left,?_,only,(extremal_open q inc left).2⟩
  intro z l u
  apply (marked_cons.mp (full z (by omega) (by omega))).resolve_left
  rw [only _ (by omega) (by omega)]
  omega

theorem source_unique (h : Admissible L) (inc : StrictMono a)
    (full : Filled L a x (x+scale L)) (lo : x < z) (hi : z < x+scale L) :
    ∃! F, F ∈ L ∧ Output F a z := by
  induction L generalizing x with
  | nil =>
    obtain ⟨_,m,_⟩ := full z lo hi
    simp at m
  | cons F L ih =>
    obtain ⟨left,right,only,no⟩ := split_extreme h inc full
    have e := only z lo hi
    have tail := (show Admissible L by rw [Admissible] at h; exact h.2.2)
    by_cases center : z = x+scale L
    · refine ⟨F,⟨List.mem_cons_self,(e.mpr center)⟩,?_⟩
      rintro G ⟨m,w⟩
      rcases List.mem_cons.mp m with eq|u
      · exact eq
      exact (no ⟨G,u,center ▸ w⟩).elim
    have t : ∃! G, G ∈ L ∧ Output G a z := by
      rw [scale_cons] at hi
      by_cases l : z < x+scale L
      · exact ih tail left lo l
      exact ih tail right (by omega) (by omega)
    obtain ⟨G,⟨m,w⟩,uq⟩ := t
    refine ⟨G,⟨List.mem_cons_of_mem _ m,w⟩,?_⟩
    rintro Q ⟨n,v⟩
    rcases List.mem_cons.mp n with rfl|l
    · exact (center (e.mp v)).elim
    exact uq Q ⟨l,v⟩

/-- Each rule except the first occurs twice at the corresponding scale.
This provides an upper restriction on its coefficient sum. -/
theorem second_ceiling {G : Form} (h : Admissible (F::G::L)) (inc : StrictMono a)
    (full : Filled (F::G::L) a x (x+scale (F::G::L))) :
    G.slope ≤ scale (G::L) := by
  obtain ⟨left,right,_⟩ := split_extreme h inc full
  have q : Admissible (G::L) := by rw [Admissible] at h; exact h.2.2
  have p := q.positive G List.mem_cons_self
  have := scale_pos (G::L)
  have e := separation p inc (midpoint q inc left) (midpoint q inc right) (by omega)
  omega

theorem marked_of_gap (h : Admissible L) (r : Generates {F | F ∈ L} a)
    (i : ℕ) : Filled L a (a i) (a (i+1)) := by
  intro z l u
  by_contra bad
  apply u.not_ge
  apply r.least i z l
  intro F m
  exact ((Coincidence.positive_forward (h.positive F m)).allowed r.inc r.pos l).mpr
    fun k _ e => bad ⟨F,m,k,e⟩

theorem gap (h : Admissible L) (r : Generates {F | F ∈ L} a) (i : ℕ) :
    a (i+1)-a i ≤ 2^L.length := width h r.inc (marked_of_gap h r i)

end Greedy.Spacing

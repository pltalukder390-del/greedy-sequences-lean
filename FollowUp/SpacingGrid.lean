module

public import FollowUp.SpacingTree

/-!
# The complete grid forced by an interval attaining the bound
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

variable {F : Form} {U L : List Form} {a : ℕ → ℤ} {x : ℤ} {i j : ℕ}

theorem scale_append (U L : List Form) : scale (U ++ L) = scale U * scale L := by
  simp [scale,pow_add]

theorem Admissible.drop (h : Admissible (U ++ L)) : Admissible L := by
  induction U with
  | nil => exact h
  | cons F U ih =>
    rw [List.cons_append,Admissible] at h
    exact ih h.2.2

def site (x : ℤ) (L : List Form) (i : ℕ) : ℤ := x+(2*(i:ℤ)+1)*scale L

theorem site_succ (x : ℤ) (L : List Form) (i : ℕ) :
    site x L (i+1) = site x L i + 2*scale L := by
  unfold site
  push_cast
  ring

theorem grid (h : Admissible (U ++ F::L)) (inc : StrictMono a)
    (full : Filled (U ++ F::L) a x (x+scale (U ++ F::L))) (lt : i < 2^U.length) :
    Output F a (site x L i) := by
  induction U generalizing x i with
  | nil =>
    have e : i = 0 := by simp at lt; omega
    simp only [List.nil_append] at h full
    simpa [site,e] using midpoint h inc full
  | cons G U ih =>
    rw [List.cons_append] at h
    rw [List.cons_append] at full
    obtain ⟨l,r,_⟩ := split_extreme h inc full
    rw [Admissible] at h
    by_cases small : i < 2^U.length
    · exact ih h.2.2 l small
    rw [List.length_cons,pow_succ] at lt
    have eq : site x L i = site (x+scale (U ++ F::L)) L (i-2^U.length) := by
      rw [scale_append,scale_cons,site,site,Nat.cast_sub (by omega)]
      unfold scale
      push_cast
      ring
    rw [eq]
    exact ih h.2.2 r (by omega)

theorem narrow_next (p : Positive F) (inc : StrictMono a)
    (lo : F.value a i < F.value a j) (hi : F.value a j < F.value a i+2*F.slope) :
    j = i+1 := by
  rcases lt_trichotomy i j with h|rfl|h
  · by_contra ne
    have := Coincidence.stride p inc (show i < i+1 by omega)
    have := Coincidence.stride p inc (show i+1 < j by omega)
    omega
  · omega
  have := Mixed.separated p inc h
  omega

theorem forced_windows (h : Admissible (U ++ F::L)) (inc : StrictMono a)
    (full : Filled (U ++ F::L) a x (x+scale (U ++ F::L))) :
    ∃ k, ∀ i < 2^U.length, F.value a (k+i) = site x L i := by
  obtain ⟨k,hk⟩ := grid h inc full (show 0 < 2^U.length by positivity)
  refine ⟨k,?_⟩
  intro i hi
  induction i with
  | zero => exact hk
  | succ i ih =>
    have e := ih (by omega)
    obtain ⟨j,v⟩ := grid h inc full hi
    have t : Admissible (F::L) := h.drop
    rw [Admissible] at t
    have lt := t.2.1
    have := scale_pos L
    have u : j = k+i+1 := by
      rw [site_succ] at v
      exact narrow_next t.1 inc (by rw [e,v]; omega) (by rw [e,v]; omega)
    rw [u] at v
    exact v

end Greedy.Spacing

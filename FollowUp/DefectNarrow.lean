module

public import FollowUp.DefectBand

/-!
# When two adjacent extra marks occur, at least one end remains uncovered
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {n : ℕ} {a : ℕ → ℤ} {x t : ℤ}

theorem unique_special (p : 0 < n) (inc : StrictMono a)
    {u v : ℤ} (h : Output (special n) a u) (g : Output (special n) a v)
    (s : u < v+n+7) (r : v < u+n+7) : u = v := by
  have b : n+7 ≤ (special n).slope := by rw [special_slope,period]; omega
  rcases lt_trichotomy u v with e|e|e
  · have := separation (special_pos n) inc h g e; omega
  · exact e
  have := separation (special_pos n) inc g h e; omega

theorem extra_four (inc : StrictMono a) (w : Covered (family n) a x (x+4)) :
    ∃ z, x ≤ z ∧ z < x+4 ∧ Marked (rest n) a z := by
  by_contra bad
  have l : 5 ≤ (special n).slope := by rw [special_slope,period]; omega
  apply four_excluded (x := x) inc (special_pos n) l
  intro z lo hi
  rcases family_mark.mp (w z lo hi) with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  exact (bad ⟨z,lo,hi,h⟩).elim

theorem triple_other (inc : StrictMono a) (w : Covered (family n) a x (x+3)) :
    ∃ z, x ≤ z ∧ z < x+3 ∧ (Output (special n) a z ∨ Marked (rest n) a z) := by
  by_contra bad
  have f (z : ℤ) (l : x ≤ z) (g : z < x+3) : Fast a z :=
    (family_mark.mp (w z l g)).resolve_right (fun m => bad ⟨z,l,g,m⟩)
  exact no_fast_triple inc x ⟨f _ le_rfl (by omega),f _ (by omega) (by omega),
    f _ (by omega) (by omega)⟩

theorem no_adjacent (p : 0 < n) (inc : StrictMono a)
    (w : Covered (family n) a x (x+n+7)) (lo : x ≤ t) (hi : t+1 < x+n+7)
    (u : Marked (rest n) a t) (v : Marked (rest n) a (t+1)) : False := by
  obtain ⟨i,a1,a2,f⟩ := triple_other inc (w.sub (le_refl x) (show x+3 ≤ x+n+7 by omega))
  obtain ⟨j,b1,b2,g⟩ := triple_other inc (w.sub (show x ≤ x+n+4 by omega)
    (show x+n+4+3 ≤ x+n+7 by omega))
  have e : ∀ s, x ≤ s → s < x+3 → Marked (rest n) a s → False := by
    intro s h k m
    obtain ⟨z,c,d,r⟩ := extra_four inc (w.sub (show x ≤ x+n+3 by omega)
      (show x+n+3+4 ≤ x+n+7 by omega))
    have := band_diameter p inc u v m r (by omega) (by omega) (by omega) (by omega)
    omega
  have si := f.resolve_right (e i a1 a2)
  rcases g with sj|r
  · have := unique_special p inc si sj (by omega) (by omega)
    omega
  obtain ⟨z,c,d,m⟩ := extra_four inc (w.sub (le_refl x) (show x+4 ≤ x+n+7 by omega))
  have := band_diameter p inc u v m r (by omega) (by omega) (by omega) (by omega)
  omega

end Greedy.Defect

module

public import FollowUp.DefectThin

/-!
# A seven-position obstruction for two further rules of separation at least five
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {a : ℕ → ℤ} {F G : Form} {x : ℤ}

theorem slow_center (inc : StrictMono a) (p : Positive F) (q : Positive G)
    (l : 5 ≤ F.slope) (r : 5 ≤ G.slope)
    (w : ∀ t, x ≤ t → t < x+7 → Fast a t ∨ Output F a t ∨ Output G a t) :
    Output F a (x+3) := by
  have ex (y : ℤ) (b : x ≤ y) (c : y ≤ x+3) :
      ∃ z, y ≤ z ∧ z < y+4 ∧ Output F a z := by
    by_contra bad
    apply four_excluded (x := y) inc q r
    intro t lt ut
    rcases w t (by omega) (by omega) with m|m|m
    · exact Or.inl m
    · exact (bad ⟨t,lt,ut,m⟩).elim
    exact Or.inr m
  obtain ⟨a0,u0,v0,g0⟩ := ex x le_rfl (by omega)
  obtain ⟨a1,u1,v1,g1⟩ := ex (x+1) (by omega) (by omega)
  obtain ⟨a2,u2,v2,g2⟩ := ex (x+2) (by omega) (by omega)
  obtain ⟨a3,u3,v3,g3⟩ := ex (x+3) (by omega) (by omega)
  have s0 := same_slow inc p l g0 g1 (by omega) (by omega)
  have s1 := same_slow inc p l g1 g2 (by omega) (by omega)
  have s2 := same_slow inc p l g2 g3 (by omega) (by omega)
  rwa [← show a0=x+3 by omega]

theorem seven_excluded (inc : StrictMono a) (p : Positive F) (q : Positive G)
    (l : 5 ≤ F.slope) (r : 5 ≤ G.slope)
    (w : ∀ t, x ≤ t → t < x+7 → Fast a t ∨ Output F a t ∨ Output G a t) : False := by
  have s := slow_center inc p q l r w
  have t := slow_center (x := x) inc q p r l
    (fun i h g => (w i h g).imp_right Or.symm)
  have f (i : ℤ) (lo : x ≤ i) (hi : i < x+3) : Fast a i := by
    rcases w i lo (by omega) with h|h|h
    · exact h
    · have := same_slow inc p l h s (by omega) (by omega); omega
    have := same_slow inc q r h t (by omega) (by omega)
    omega
  exact no_fast_triple inc x ⟨f _ le_rfl (by omega),f _ (by omega) (by omega),
    f _ (by omega) (by omega)⟩

theorem family_mark {n : ℕ} :
    Marked (family n) a x ↔ Fast a x ∨ Output (special n) a x ∨ Marked (rest n) a x := by
  simp only [family,marked_cons,fast_iff,or_assoc]

theorem small_seven : Uniform (family 0) 7 := by
  intro a inc x y w
  by_contra! h
  apply seven_excluded (x := x) inc (special_pos 0) (extra_pos 0 0)
    (by decide +kernel) (by decide +kernel)
  intro t l u
  have := family_mark.mp (w t l (by omega))
  simpa [rest,Marked] using this

end Greedy.Defect

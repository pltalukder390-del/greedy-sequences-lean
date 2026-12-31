module

public import FollowUp.CoincidenceFourth
public import FollowUp.CoincidenceForcing

/-!
# No different backward coefficient can reproduce the target
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

variable {h : ℕ} {hh : 0 < h} {a : ℕ → ℤ} {F : Form} {c : ℤ} {hc : 0 < c}

/-- Until the backward rule can reach 1, every unit omission must be
caused by an image of the positive rule. -/
theorem early_skip (p : Positive F) (r : Several.Run F (back c hc) a)
    (i : ℕ) (low : a i ≤ c) (jump : a i+1 < a (i+1)) :
    ∃ j, F.value a j = a i+1 := by
  by_contra! none
  apply jump.not_ge
  apply r.least i _ (by omega)
  · exact ((positive_forward p).allowed r.inc r.pos (by omega)).mpr fun j _ => none j
  apply (short (F := back c hc) rfl _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j lt
    rw [back_value]
    have := mul_pos hc (sub_pos.mpr (r.inc (show j < j+1 by omega)))
    have := r.inc lt
    omega
  · rw [back_trial,show a i+1-a i=1 by omega,mul_one]
    omega
  intro j _
  rw [back_trial,show a i+1-a i=1 by omega,mul_one]
  have := r.pos j
  omega

theorem not_smaller (s : (Target h hh).Run a) (r : Several.Run F (back c hc) a) :
    (h : ℤ) ≤ c := by
  by_contra! bad
  have m : Move a (c+1) 1 := by
    refine ⟨c.toNat,?_,?_⟩
    · rw [initial s (by omega)]
      omega
    rw [initial s (by omega)]
    omega
  exact m.incompatible r (first_block s (by omega) (by omega))

theorem not_larger (p : Positive F) (s : (Target h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (back c hc) a) : c ≤ (h : ℤ)+2 := by
  by_contra! gt
  have a0 := initial s (le_refl h)
  have a1 := first_jump s
  have a2 := second_hole s two
  obtain ⟨i,e⟩ := early_skip p r h (by omega) (by omega)
  have eq : i = 0 := by
    by_contra! bad
    have := Mixed.separated p s.inc (show 0 < i by omega)
    have pos := (s.pos (0+F.d)).trans (p.above s.pos 0 (s.pos (0+F.d)))
    change 0 < F.value a 0 at pos
    obtain ⟨j,aj⟩ := first_block s pos (by omega)
    exact r.avoids p.wide 0 j aj.symm
  subst i
  obtain ⟨j,w⟩ := early_skip p r (h+1) (by omega)
    (by rw [show h+1+1=h+2 by omega]; omega)
  by_cases zero : j = 0
  · subst j; omega
  have := stride_three p s (show F.value a 0 = (h : ℤ)+2 by omega)
    (show 0 < j by omega)
  omega

/-- A second backward rule can only reproduce itself. -/
theorem same_backward (p : Positive F) (s : (Target h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (back c hc) a) : c = (h : ℤ) := by
  have l := not_smaller s r
  have u := not_larger p s two r
  by_contra! bad
  obtain ⟨x,_,m,hit⟩ := unit_witness s (c := c) (by omega)
  exact m.incompatible r hit

end Greedy.Coincidence

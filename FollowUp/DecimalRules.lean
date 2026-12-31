module

public import FollowUp.Ends

/-!
# Removing the independent scale from the recurrence

Every output of the second rule from a gap of two is already forced by
the first rule. From a gap of one, the only outputs not already forced are
100h+37 with h a positive hole divisible by m. In fact the entire progression
37 modulo 100m is absent. This gives a decimal recurrence with a periodic
exception, even though neither rule is redundant.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal
open Several

variable {m : ℕ} {a : ℕ → ℤ} {x : ℤ}

theorem mod10 (hm : m%10 = 3) (x : ℤ) : ((m:ℤ)*x)%10 = (3*x)%10 := by
  have h : (m:ℤ)%10 = 3 := by omega
  rw [Int.mul_emod,h,Int.mul_emod (3:ℤ) x 10]
  rfl

theorem short_end (hm : m%10 = 3) (h : Process m a) (hx : 0 < x)
    (hx' : End (x+1)) : ¬ Occurs a (10*((m:ℤ)*x)+7) := by
  have p : 0 < m := by omega
  have ne : ¬ End ((m:ℤ)*x) ∧ ¬ End ((m:ℤ)*x+1) := by
    have mod := mod10 hm x
    unfold End at *
    rcases hx' with l|r <;> omega
  exact h.omit forwardF (out7 h (duo p h (by positivity) ne.1 ne.2))

theorem G4_subset (hm : m%10 = 3) (h : Process m a)
    (out : Output (G m) a (10*x+4)) : Output F a (10*x+4) := by
  have p : 0 < m := by omega
  obtain ⟨j,e⟩ := out
  rw [valG p] at e
  have := gap p h j
  have := h.inc (show j < j+1 by omega)
  have two : a (j+1)-a j = 2 := by omega
  have shape : x = 10*((m:ℤ)*a j)+7 := by omega
  have hj := h.pos j
  have no : ¬ Occurs a (a j+1) := h.between (i := j) (by omega) (by omega)
  rw [shape]
  exact out4 p h (by positivity) (short_end hm h hj (ends p h (by omega) no))

theorem miss4 (hm : m%10 = 3) (h : Process m a) (hx : 0 ≤ x) :
    ¬ Occurs a (10*x+4) ↔ 0 < x ∧ ¬ Occurs a x := by
  rw [h.hole forwardF (forwardG m) (by omega),← F4_iff (x := x) (by omega) h]
  exact ⟨fun o => o.elim id (G4_subset hm h),Or.inl⟩

theorem forcedDuo (hm : m%10 = 3) (h : Process m a) (hx : 0 < x)
    (absent : ¬ Occurs a ((m:ℤ)*x)) : Duo a x := by
  have p : 0 < m := by omega
  have e := ends p h (by positivity) absent
  have mod := mod10 hm x
  have last : x%10 = 8 ∨ x%10 = 9 := by
    unfold End at e
    rcases e with l|r <;> omega
  apply duo p h hx <;> unfold End <;> omega

theorem F37_iff (hm : m%10 = 3) (h : Process m a) (hx : 0 < x) :
    Output F a (100*((m:ℤ)*x)+37) ↔ Occurs a ((m:ℤ)*x) := by
  have p : 0 < m := by omega
  have pos : 0 < (m:ℤ)*x := by positivity
  have always : Occurs a (10*((m:ℤ)*x)+3) := hit p h (by omega) (by unfold End; omega)
  rw [show 100*((m:ℤ)*x)+37 = 10*(10*((m:ℤ)*x)+3)+7 by ring,
    F7_iff p h,Duo,and_iff_right always,show 10*((m:ℤ)*x)+3+1 = 10*((m:ℤ)*x)+4 by ring]
  exact not_iff_not.mp ((miss4 hm h pos.le).trans (and_iff_right pos))

/-- The first term 37 of the progression is covered by the first rule. -/
theorem forced (hm : m%10 = 3) (h : Process m a) (hx : 0 ≤ x) :
    ¬ Occurs a (100*((m:ℤ)*x)+37) := by
  have p : 0 < m := by omega
  rcases eq_or_lt_of_le hx with zero|pos
  · subst x
    have four : Occurs a (10*0+4) := by
      by_contra no
      have := ((miss4 hm h (x := 0) le_rfl).mp no).1
      omega
    have d : Duo a 3 := ⟨hit p h (by decide) (by unfold End; decide),four⟩
    simpa using h.omit forwardF (out7 h d)
  by_cases yes : Occurs a ((m:ℤ)*x)
  · exact h.omit forwardF ((F37_iff hm h pos).mpr yes)
  exact h.swap.omit (forwardG m) (out37 p h (forcedDuo hm h pos yes))

def Extra (m : ℕ) (x : ℤ) := ∃ y : ℤ, 0 ≤ y ∧ x = 10*((m:ℤ)*y)+3

theorem miss7 (hm : m%10 = 3) (h : Process m a) (hx : 0 ≤ x) :
    ¬ Occurs a (10*x+7) ↔ Duo a x ∨ Extra m x := by
  have p : 0 < m := by omega
  constructor
  · intro no
    rcases (h.hole forwardF (forwardG m) (by omega)).mp no with first|⟨j,e⟩
    · exact Or.inl ((F7_iff p h).mp first)
    rw [valG p] at e
    have := gap p h j
    have := h.inc (show j < j+1 by omega)
    exact Or.inr ⟨a j,(h.pos j).le,by omega⟩
  rintro (d|⟨y,hy,rfl⟩)
  · exact h.omit forwardF (out7 h d)
  rw [show 10*(10*((m:ℤ)*y)+3)+7 = 100*((m:ℤ)*y)+37 by ring]
  exact forced hm h hy

/-- Characterize the exact contribution that would disappear if only
the first rule's output list were kept. -/
theorem exclusive_iff (hm : m%10 = 3) (h : Process m a) :
    Output (G m) a x ∧ ¬ Output F a x ↔
    ∃ y : ℤ, 0 < y ∧ ¬ Occurs a ((m:ℤ)*y) ∧ x = 100*((m:ℤ)*y)+37 := by
  have p : 0 < m := by omega
  constructor
  · rintro ⟨⟨j,rfl⟩,no⟩
    have u := h.inc (show j < j+1 by omega)
    have v := gap p h j
    have one : a (j+1)-a j = 1 := by
      by_contra bad
      have eq : (G m).value a j = 10*(10*((m:ℤ)*a j)+7)+4 := by rw [valG p]; omega
      exact no (eq.symm ▸ G4_subset hm h ⟨j,eq⟩)
    rw [valG p,one,mul_one] at no ⊢
    exact ⟨a j,h.pos j,fun yes => no ((F37_iff hm h (h.pos j)).mpr yes),rfl⟩
  rintro ⟨y,hy,absent,rfl⟩
  exact ⟨out37 p h (forcedDuo hm h hy absent),fun out => absent ((F37_iff hm h hy).mp out)⟩

end Greedy.Decimal

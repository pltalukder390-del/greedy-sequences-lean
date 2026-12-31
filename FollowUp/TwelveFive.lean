module

public import FollowUp.TwelveHead

/-!
# Short windows forced by an early mark
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {a : ℕ → ℤ} {P Q : Form} {x y z : ℤ}

theorem no_three (p : Positive P) (r : Several.Run P Q a) (t : Nine a) :
    P.value a 0 ≠ 3 := by
  intro e
  have bound := above_ends p r 0
  have low := r.growth (0+P.d)
  have dw := p.wide
  have f := p.first
  have l := p.last
  obtain ⟨a0,a1,a2,a3,_,a5,_⟩ := t
  have d : P.d = 1 := by omega
  simp [Form.value,Form.trial,d,a0,a1] at e
  have c0 : P.c 0 = 1 := by omega
  have last : P.last = 1 := by omega
  apply r.avoids p.wide 2 5
  simp [Form.value,Form.trial,d,c0,last,a2,a3,a5]

theorem initial_five (p : Positive P) (r : Several.Run P Q a) (ne : P.value a 0 ≠ 3)
    (hit : ∃ i, P.value a i = 5) : P.value a 0 = 5 := by
  obtain ⟨i,e⟩ := hit
  by_cases eq : i = 0
  · rwa [eq] at e
  have := Mixed.separated p r.inc (show 0 < i by omega)
  have := above_ends p r 0
  have := r.growth (0+P.d)
  have := r.first
  have := p.wide
  omega

theorem short_five (p : Positive P) (r : Several.Run P Q a)
    (hy : 5 ≤ a 3) (e : P.value a 0 = 5) : P.d = 1 ∨ P.d = 2 := by
  have := above_ends p r 0
  have := r.first
  have := p.wide
  by_contra! bad
  have := r.inc.monotone (show 3 ≤ 0+P.d by omega)
  omega

/-- At lag one the only possible coefficient vectors giving the value five. -/
theorem first_pair (p : Positive P) (t : Head a x y z)
    (d : P.d = 1) (e : P.value a 0 = 5) :
    (P.c 0 = 1 ∧ P.last = 2) ∨ (P.c 0 = 3 ∧ P.last = 1) := by
  simp [Form.value,Form.trial,d,t.a0,t.a1] at e
  have := p.first
  have := p.last
  omega

theorem in_between (p : Positive P) (inc : StrictMono a) {j : ℕ}
    (lo : P.value a j < z) (hi : z < P.value a (j+1)) : ¬ ∃ i, P.value a i = z := by
  rintro ⟨i,rfl⟩
  rcases lt_trichotomy i j with lt|rfl|gt
  · have := Mixed.separated p inc lt; omega
  · omega
  by_cases e : i = j+1
  · subst i; omega
  have := Mixed.separated p inc (show j+1 < i by omega)
  omega

theorem two_entries (d : P.d = 1) (a : ℕ → ℤ) (i : ℕ) :
    P.value a i = P.c 0*a i + P.last*a (i+1) := by simp [Form.value,Form.trial,d]

theorem third_terms (d : P.d = 2) (a : ℕ → ℤ) (i : ℕ) :
    P.value a i = P.c 0*a i + P.c 1*a (i+1) + P.last*a (i+2) := by
  simp [Form.value,Form.trial,d,sum_range_succ]

theorem lag_value (p : LagTwo P) (a : ℕ → ℤ) (i : ℕ) :
    P.value a i = a i+a (i+2) := by
  rcases p with ⟨d,f,z,l⟩
  simp [third_terms d,f,z,l]

end Greedy.Twelve

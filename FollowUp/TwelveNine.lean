module

public import FollowUp.TwelveFive

/-!
# Forcing both rules from the nine-period prefix
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {a : ℕ → ℤ} {P Q : Form} {c z : ℤ} {hc : 0 < c}

theorem front_bound (inc : StrictMono a) (last : 11 < a 6)
    {i : ℕ} (mark : (front c hc).value a i ≤ 12) : i < 5 := by
  rw [front_value] at mark
  have := mul_pos hc (sub_pos.mpr (inc (show i < i+1 by omega)))
  by_contra! big
  have := inc.monotone (show 6 ≤ i+1 by omega)
  omega

theorem no_front_nine (r : Several.Run P (front 1 (by decide)) a) (t : Nine a)
    (hz : z = 5 ∨ z = 12) : ¬∃ i, (front 1 (by decide)).value a i = z := by
  rintro ⟨i,e⟩
  have b := front_bound r.inc t.last (e.le.trans (by omega))
  rw [front_value] at e
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [t.a0,t.a1,t.a2,t.a3,t.a4,t.a5] at e <;> omega

def NineChoices (P : Form) := LagTwo P ∨ Two P 1 2 ∨ Two P 3 1

theorem nine_candidates (p : Positive P) (r : Several.Run P (front 1 (by decide)) a)
    (t : Nine a) : NineChoices P := by
  have a2 := t.a2
  have a3 := t.a3
  have h5 := (missing p r (z := 5) 2 (by omega)
    (by change 5 < a 3; omega)).resolve_right (no_front_nine r t (Or.inl rfl))
  have e := initial_five p r (no_three p r t) h5
  rcases short_five p r (by omega) e with d|d
  · rcases first_pair p t d e with ⟨f,l⟩|⟨f,l⟩
    · exact Or.inr (Or.inl ⟨d,f,l⟩)
    exact Or.inr (Or.inr ⟨d,f,l⟩)
  have := p.first
  have := p.last
  have := p.nonneg 1 (by omega)
  simp [third_terms d,t.a0,t.a1,t.a2] at e
  exact Or.inl ⟨d,by omega,by omega,by omega⟩

theorem rule_nine (p : Positive P) (r : Several.Run P (front 1 (by decide)) a)
    (t : Nine a) (a6 : 12 < a 6) : LagTwo P := by
  have a5 := t.a5
  have h12 := (missing p r (z := 12) 5 (by omega) a6).resolve_right
    (no_front_nine r t (Or.inr rfl))
  rcases nine_candidates p r t with good|⟨d,f,l⟩|⟨d,f,l⟩
  · exact good
  · exfalso
    apply in_between p r.inc (j := 1) _ _ h12 <;>
      simp [two_entries d,t.a1,t.a2,t.a3,f,l]
  exfalso
  apply in_between p r.inc (j := 1) _ _ h12 <;>
    simp [two_entries d,t.a1,t.a2,t.a3,f,l]

theorem nine_coefficient (p : Positive P) (r : Several.Run P (front c hc) a) (t : Nine a) :
    c = 1 := by
  have a1 := t.a1
  have a2 := t.a2
  have e : c = 1 := by
    by_contra! bad
    rcases missing p r (z := 3) 1 (by omega) (by change 3 < a 2; omega)
      with ⟨j,v⟩|⟨j,v⟩
    · by_cases hj : j = 0
      · subst j; exact no_three p r t v
      have := Mixed.separated p r.inc (show 0 < j by omega)
      have := above_ends p r 0
      have := r.pos (0+P.d)
      have := r.pos 0
      omega
    have := front_min r j
    omega
  exact e

theorem nine_back (p : Positive P) (r : Several.Run P (back c hc) a) (t : Nine a) :
    False := by
  by_cases eq : c = 1
  · subst c
    have bad := r.swap.avoids (show 0 < (1 : ℕ) by omega) 2 0
    simp [back_value,t.a0,t.a2,t.a3] at bad
  have a1 := t.a1
  have a2 := t.a2
  obtain ⟨j,v⟩ := early_skip p r 1 (by omega) (by change a 1+1 < a 2; omega)
  by_cases hj : j = 0
  · subst j; exact no_three p r t (by omega)
  have := Mixed.separated p r.inc (show 0 < j by omega)
  have := above_ends p r 0
  have := r.pos (0+P.d)
  have := r.pos 0
  omega

end Greedy.Twelve

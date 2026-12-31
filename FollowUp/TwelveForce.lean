module

public import FollowUp.TwelveEight

/-!
# Identification from integer positions one through twelve
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {a : ℕ → ℤ} {P Q : Form} {c : ℤ} {hc : 0 < c}

theorem two_marks (p : Positive P) (r : Several.Run P Q a) (t : Eight a)
    (v5 : ∃ i, P.value a i = 5) (v8 : ∃ i, P.value a i = 8)
    : Two P 1 2 := by
  have no : P.value a 0 ≠ 3 := by rw [← t.a2]; exact r.avoids p.wide _ _
  have e := initial_five p r no v5
  have h := t.a3
  rcases short_five p r (by omega) e with d|d
  · rcases first_pair p t d e with ⟨f,l⟩|⟨f,l⟩
    · exact ⟨d,f,l⟩
    exfalso
    apply in_between p r.inc (j := 0) (by omega) _ v8
    simp [two_entries d,t.a1,t.a2,f,l]
  exfalso
  have := p.first
  have := p.last
  have := p.nonneg 1 (by omega)
  have eq := e
  simp [third_terms d,t.a0,t.a1,t.a2] at eq
  apply in_between p r.inc (j := 0) (by omega) _ v8
  simp [third_terms d,t.a1,t.a2,t.a3]
  omega

theorem eight_back (p : Positive P) (r : Several.Run P (back c hc) a) (t : Eight a) :
    c = 2 ∧ Two P 1 2 := by
  have no := r.swap.avoids (show 0 < (1 : ℕ) by omega) 1 0
  simp [back_value,t.a0,t.a1,t.a2] at no
  have a2 := t.a2
  have a3 := t.a3
  have a4 := t.a4
  have a5 := t.a5
  have eq : c = 2 := by
    by_contra! bad
    have b := local_bound p r (i := 2) (k := 1) (by omega) (by omega)
    rw [show (2:ℕ)+1 = 3 by rfl] at b
    omega
  subst c
  refine ⟨rfl,two_marks p r t ?_ ?_⟩
  · apply back_mark p r 2 (by omega) (by change 5 < a 3; omega)
    rintro ⟨j,e⟩
    have := r.pos j
    omega
  · apply back_mark p r 4 (by omega) (by change 8 < a 5; omega)
    apply before r.inc (i := 3) (by omega) _ (by omega)
    change a 2 < _
    omega

theorem no_back_twelve (p : Positive P) (r : Several.Run P (back c hc) a)
    (t : Eight a) (a6 : 12 < a 6) : False := by
  obtain ⟨rfl,d,f,l⟩ := eight_back p r t
  have a4 := t.a4
  have a5 := t.a5
  have v12 : ∃ i, P.value a i = 12 := by
    apply back_mark p r 5 (by omega) a6
    apply before r.inc (i := 5) (by omega) _ (by omega)
    change a 4 < _
    omega
  apply in_between p r.inc (j := 1) _ _ v12
  · simp [two_entries d,t.a1,t.a2,f,l]
  simp [two_entries d,t.a2,t.a3,f,l]

theorem through_eleven8 (p : Positive P) {k : ℤ} {ok : k ≠ 0 ∧ k ≠ 1}
    (r : Several.Run P (signed k ok) a) (t : Eight a) :
    (k = -2 ∧ LagTwo P) ∨ (k = 3 ∧ Two P 1 2) := by
  unfold signed at r
  split at r
  · obtain ⟨h,part⟩ := eight_front p r t
    exact Or.inl ⟨by omega,part⟩
  obtain ⟨h,part⟩ := eight_back p r t
  exact Or.inr ⟨by omega,part⟩

theorem through_eleven9 (p : Positive P) {k : ℤ} {ok : k ≠ 0 ∧ k ≠ 1}
    (r : Several.Run P (signed k ok) a) (t : Nine a) :
    k = -1 ∧ NineChoices P := by
  unfold signed at r
  split at r
  · have h := nine_coefficient p r t
    have e : k = -1 := by omega
    subst k
    exact ⟨rfl,nine_candidates p r t⟩
  exact False.elim (nine_back p r t)

theorem eight_rules (p : Positive P) {k : ℤ} {ok : k ≠ 0 ∧ k ≠ 1}
    (r : Several.Run P (signed k ok) a) (t : Eight a) (a6 : 12 < a 6) :
    k = -2 ∧ LagTwo P := by
  unfold signed at r
  split at r
  · obtain ⟨h,part⟩ := eight_front p r t
    exact ⟨by omega,part⟩
  exact False.elim (no_back_twelve p r t a6)

theorem nine_rules (p : Positive P) {k : ℤ} {ok : k ≠ 0 ∧ k ≠ 1}
    (r : Several.Run P (signed k ok) a) (t : Nine a) (a6 : 12 < a 6) :
    k = -1 ∧ LagTwo P := by
  unfold signed at r
  split at r
  · have h := nine_coefficient p r t
    have e : k = -1 := by omega
    subst k
    exact ⟨rfl,rule_nine p r t a6⟩
  exact False.elim (nine_back p r t)

end Greedy.Twelve

module

public import FollowUp.TwelveNine

/-!
# The marks at eight and ten force lag two
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {a : ℕ → ℤ} {P Q : Form} {c z : ℤ} {hc : 0 < c}

theorem no_front_eight (r : Several.Run P (front 2 (by decide)) a) (t : Eight a)
    (hz : z = 8 ∨ z = 10) : ¬∃ i, (front 2 (by decide)).value a i = z := by
  rintro ⟨i,e⟩
  have b := front_bound r.inc t.last (e.le.trans (by omega))
  rw [front_value] at e
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [t.a0,t.a1,t.a2,t.a3,t.a4,t.a5] at e <;> omega

theorem forced_sum (p : Positive P) (r : Several.Run P Q a)
    (h8 : ∃ i, P.value a i = 8) (h10 : ∃ i, P.value a i = 10) :
    P.slope = 2 ∧ ∃ i, P.value a i = 8 ∧ P.value a (i+1) = 10 := by
  obtain ⟨i,v⟩ := h8
  obtain ⟨j,w⟩ := h10
  have l : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · omega
    have := Mixed.separated p r.inc gt
    omega
  have := stride p r.inc l
  have := p.large
  have eq : i+1 = j := by
    by_contra! bad
    have := Mixed.separated p r.inc (show i < i+1 by omega)
    have := Mixed.separated p r.inc (show i+1 < j by omega)
    omega
  exact ⟨by omega,i,v,by rwa [eq]⟩

theorem two_ends (p : Positive P) (r : Several.Run P Q a) (t : Eight a)
    (two : P.slope = 2) (i : ℕ) (v : P.value a i = 8)
    (w : P.value a (i+1) = 10) : LagTwo P := by
  rw [endpoints p two] at v w
  have lt : i < i+P.d := by have := p.wide; omega
  have i1 : i ≤ 1 := by
    by_contra! bad
    have := r.inc.monotone (show 2 ≤ i by omega)
    have := r.inc.monotone (show 3 ≤ i+P.d by omega)
    have := t.a2
    have := t.a3
    omega
  have d : P.d = 2 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · have : 0+P.d = 4 := r.inc.injective (by have := t.a0; have := t.a4; omega)
      simp [show 0+1+P.d = 5 by omega,t.a5,t.a1] at w
    have : 1+P.d = 3 := r.inc.injective (by have := t.a1; have := t.a3; omega)
    omega
  simp [Form.slope,d,sum_range_succ] at two
  have := p.first
  have := p.last
  have := p.nonneg 1 (by omega)
  exact ⟨d,by omega,by omega,by omega⟩

theorem rule_eight (p : Positive P) (r : Several.Run P (front 2 (by decide)) a) (t : Eight a) :
    LagTwo P := by
  have a4 := t.a4
  have a5 := t.a5
  have h8 := (missing p r (z := 8) 4 (by omega)
    (by change 8 < a 5; omega)).resolve_right (no_front_eight r t (Or.inl rfl))
  have h10 := (missing p r (z := 10) 4 (by omega)
    (by change 10 < a 5; omega)).resolve_right (no_front_eight r t (Or.inr rfl))
  obtain ⟨two,i,v,w⟩ := forced_sum p r h8 h10
  exact two_ends p r t two i v w

theorem eight_front (p : Positive P) (r : Several.Run P (front c hc) a) (t : Eight a) :
    c = 2 ∧ LagTwo P := by
  have no := r.swap.avoids (show 0 < (1 : ℕ) by omega)
  have a2 := t.a2
  have a3 := t.a3
  have e : c = 2 := by
    by_contra! bad
    have u := no 0 2
    have v := no 1 3
    simp [front_value,t.a0,t.a1,t.a2,t.a3] at u v
    have lower : 4 ≤ c := by omega
    apply separate_pair p r.inc (x := 4)
    · rcases missing p r (z := 4) 2 (by omega) (by change 4 < a 3; omega)
        with h|⟨j,mark⟩
      · exact h
      have := front_min r j; omega
    rcases missing p r (z := 5) 2 (by omega) (by change 5 < a 3; omega)
      with h|⟨j,mark⟩
    · exact h
    have := front_min r j; omega
  subst c
  exact ⟨rfl,rule_eight p r t⟩

end Greedy.Twelve

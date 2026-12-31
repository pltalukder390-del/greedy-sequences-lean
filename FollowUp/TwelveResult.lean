module

public import FollowUp.TwelveOptions

/-!
# Sharp recognition of the two mixed examples in Table 5.1
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

def skip : Form where
  d := 2
  c i := if i = 0 then 1 else 0
  last := 1
  last_ne := by decide

theorem skip_pos : Positive skip :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem skip_lag : LagTwo skip := by unfold LagTwo; decide

theorem table8 : Several.Run skip (signed (-2) (by decide)) oct :=
  oct_pair skip_pos skip_lag

theorem table9 : Several.Run skip (signed (-1) (by decide)) nonet :=
  nonet_pair skip_pos skip_lag

theorem view8 : View oct 3 6 7 := by
  intro n l u
  rw [oct_spec,s8,r8]
  omega

theorem view9 : View nonet 4 7 8 := by
  intro n l u
  rw [nonet_spec,s9,r9]
  omega

variable {P : Form} {a : ℕ → ℤ} {k : ℤ} {hk : k ≠ 0 ∧ k ≠ 1}

theorem options8 (p : Positive P) (r : Several.Run P (signed k hk) a) :
    Seen a 3 6 7 11 ↔ (k = -2 ∧ LagTwo P) ∨ (k = 3 ∧ Two P 1 2) := by
  constructor
  · exact fun v => through_eleven8 p r (read_head r (by decide) (by decide) v)
  rintro (⟨rfl,w⟩|⟨rfl,w⟩)
  · rw [r.unique (oct_pair p w)]
    exact fun n l h => view8 n l (by omega)
  have e : Two alt 1 2 := by unfold Two; decide
  exact (prefix_of_test (w.copy e r) rfl rfl oct_inc (by decide) test8 view8).1

theorem options9 (p : Positive P) (r : Several.Run P (signed k hk) a) :
    Seen a 4 7 8 11 ↔ k = -1 ∧ NineChoices P := by
  constructor
  · exact fun v => through_eleven9 p r (read_head r (by decide) (by decide) v)
  rintro ⟨rfl,w|w|w⟩
  · rw [r.unique (nonet_pair p w)]
    exact fun n l h => view9 n l (by omega)
  · have e : Two alt 1 2 := by unfold Two; decide
    exact (prefix_of_test (w.copy e r) rfl rfl nonet_inc (by decide) test9 view9).1
  have e : Two third 3 1 := by unfold Two; decide
  exact (prefix_of_test (w.copy e r) rfl rfl nonet_inc (by decide) test31 view9).1

theorem identify8 (p : Positive P) (r : Several.Run P (signed k hk) a) :
    View a 3 6 7 ↔ k = -2 ∧ LagTwo P := by
  constructor
  · exact fun v => eight_rules p r (read_head r (by decide) (by decide) v)
      (leaves_out r (by decide) v)
  rintro ⟨rfl,w⟩
  rw [r.unique (oct_pair p w)]
  exact view8

theorem identify9 (p : Positive P) (r : Several.Run P (signed k hk) a) :
    View a 4 7 8 ↔ k = -1 ∧ LagTwo P := by
  constructor
  · exact fun v => nine_rules p r (read_head r (by decide) (by decide) v)
      (leaves_out r (by decide) v)
  rintro ⟨rfl,w⟩
  rw [r.unique (nonet_pair p w)]
  exact view9

theorem complete8 (p : Positive P) (r : Several.Run P (signed k hk) a)
    (v : View a 3 6 7) :
    a = oct ∧ (∀ z, Occurs a z ↔ s8 z) ∧ Exact (Occurs a) 12 8 r8 ∧
    Rival a (signed 3 (by decide)) := by
  obtain ⟨rfl,w⟩ := (identify8 p r).mp v
  rw [r.unique (oct_pair p w)]
  exact ⟨rfl,oct_spec,oct_exact,sharp8⟩

theorem complete9 (p : Positive P) (r : Several.Run P (signed k hk) a)
    (v : View a 4 7 8) :
    a = nonet ∧ (∀ z, Occurs a z ↔ s9 z) ∧ Exact (Occurs a) 2 9 r9 ∧
    Rival a (signed (-1) (by decide)) := by
  obtain ⟨rfl,w⟩ := (identify9 p r).mp v
  rw [r.unique (nonet_pair p w)]
  exact ⟨rfl,nonet_spec,nonet_exact,sharp9⟩

end Greedy.Twelve

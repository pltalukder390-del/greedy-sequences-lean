module

public import FollowUp.TwelvePrefix

/-!
# Two genuine infinite runs agree through eleven and change at twelve
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

def Through (a b : ℕ → ℤ) (n : ℤ) : Prop :=
  ∀ x : ℤ, 0 < x → x ≤ n → (Occurs a x ↔ Occurs b x)

def Rival (a : ℕ → ℤ) (Q : Form) : Prop :=
  ∃ b, Several.Run alt Q b ∧ Through a b 11 ∧ ¬ Occurs a 12 ∧ Occurs b 12

theorem rival {a : ℕ → ℤ} {Q : Form} (inc : StrictMono a)
    (hi : 12 < a 6) (d : Q.d = 1) (nz : Q.last ≠ 1)
    (t : Test alt Q (flip12 a) 6) : Rival a Q := by
  let b := Mixed.chain alt Q
  have r : Several.Run alt Q b := Mixed.survives (Mixed.positive_room alt_pos) nz
  have eq := test_eq rfl d r t
  have u : b 6 = 12 := eq 6 (by decide)
  have prev (j : ℕ) (l : j < 6) : b j = a j := by
    rw [eq _ (by omega),flip12,ite_eq_right (show j ≠ 6 by omega)]
  refine ⟨b,r,?_,?_,6,u⟩
  · intro x _ hx
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,prev i (inc.lt_iff_lt.mp (by omega))⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,(prev i (r.inc.lt_iff_lt.mp (by omega))).symm⟩
  rintro ⟨i,e⟩
  have l := inc.lt_iff_lt.mp (show a i < a 6 by omega)
  have := r.inc l
  have := prev i l
  omega

theorem sharp8 : Rival oct (signed 3 (by decide)) :=
  rival oct_inc (by decide) rfl (by decide) test8

theorem sharp9 : Rival nonet (signed (-1) (by decide)) :=
  rival nonet_inc (by decide) rfl (by decide) test9

end Greedy.Twelve

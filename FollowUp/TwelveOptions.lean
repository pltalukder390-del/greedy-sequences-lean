module

public import FollowUp.TwelveSharp

/-!
# All three alternatives are realized
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

variable {P R Q : Form} {a b : ℕ → ℤ} {x y z : ℤ}

theorem real_run (p : Positive P) (k : ℤ) (hk : k ≠ 0 ∧ k ≠ 1) :
    ∃! a, Several.Run P (signed k hk) a := by
  apply Mixed.unique_survival (Mixed.positive_room p)
  rw [(signed_coeff k hk).2.2]
  omega

theorem Two.copy {f l : ℤ} (d : Two P f l) (e : Two R f l) (r : Several.Run P Q a) :
    Several.Run R Q a := by
  rcases d with ⟨dp,fp,lp⟩
  rcases e with ⟨dr,fr,lr⟩
  have eq (i : ℕ) (w : ℤ) : Allowed P a (i+1) w ↔ Allowed R a (i+1) w := by
    rw [short dp,short dr]
    simp [Form.Legal,Form.trial,Form.value,dp,dr,fp,fr,lp,lr]
  refine ⟨r.first,r.inc,?_,?_⟩
  · intro n h
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    rw [← eq]
    exact r.accepts _ h
  intro i w lo u v
  exact r.least i w lo ((eq i _).mpr u) v

abbrev third := weights 3 1 (by decide)

theorem third_pos : Positive third :=
  ⟨by decide,by decide,by decide,fun _ _ => by simp [third,weights]⟩

theorem test31 : Test third (front 1 (by decide)) (flip12 nonet) 6 := by decide +kernel

theorem prefix_of_test (r : Several.Run P Q a) (dp : P.d = 1) (dq : Q.d = 1)
    (inc : StrictMono b) (hi : 12 < b 6) (test : Test P Q (flip12 b) 6)
    (v : View b x y z) : Seen a x y z 11 ∧ Occurs a 12 := by
  have e := test_eq dp dq r test
  have u : a 6 = 12 := e 6 (by decide)
  have prev (j : ℕ) (l : j < 6) : a j = b j := by
    rw [e _ (by omega),flip12,ite_eq_right (show j ≠ 6 by omega)]
  refine ⟨?_,6,u⟩
  intro n l h
  rw [← v n l (by omega)]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,(prev i (r.inc.lt_iff_lt.mp (by omega))).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,prev i (inc.lt_iff_lt.mp (by omega))⟩

end Greedy.Twelve

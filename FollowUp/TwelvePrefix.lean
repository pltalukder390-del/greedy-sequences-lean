module

public import FollowUp.TwelveCover8
public import FollowUp.TwelveCover9

/-!
# Finite certificates for pairs of two-entry rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

/-- All accepted steps and every intervening integer are tested directly. -/
def Test (P Q : Form) (b : ℕ → ℤ) (n : ℕ) : Prop :=
  b 0 = 1 ∧ ∀ i < n, b i < b (i+1) ∧ P.Legal b i (b (i+1)) ∧
    Q.Legal b i (b (i+1)) ∧ ∀ t < (b (i+1)-b i).toNat,
      0 < t → ¬ (P.Legal b i (b i+t) ∧ Q.Legal b i (b i+t))

instance (P Q : Form) (b : ℕ → ℤ) (n : ℕ) : Decidable (Test P Q b n) := by
  unfold Test
  infer_instance

variable {P Q : Form} {a b : ℕ → ℤ} {n : ℕ}

theorem test_eq (hp : P.d = 1) (hq : Q.d = 1) (r : Several.Run P Q a)
    (t : Test P Q b n) (j : ℕ) (hj : j ≤ n) : a j = b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [r.first,t.1]
    | succ i =>
      have eq (j : ℕ) (h : j < i+1) := ih j h (by omega)
      have rev := fun j hj => (eq j hj).symm
      have prev := eq i (by omega)
      obtain ⟨l,f,g,ex⟩ := t.2 i (by omega)
      have up := r.least i _ (prev ▸ l)
        (((short hp _ _ _).mpr f).transfer rev)
        (((short hq _ _ _).mpr g).transfer rev)
      apply le_antisymm up
      by_contra! lo
      have := r.inc (show i < i+1 by omega)
      obtain ⟨af,ag⟩ := r.accepts (i+1) (by omega)
      apply ex (a (i+1)-b i).toNat (by omega) (by omega)
      rw [show b i+↑(a (i+1)-b i).toNat = a (i+1) by omega]
      exact ⟨(short hp _ _ _).mp (af.transfer eq),(short hq _ _ _).mp (ag.transfer eq)⟩

abbrev alt := weights 1 2 (by decide)

theorem alt_pos : Positive alt :=
  ⟨by decide,by decide,by decide,fun _ _ => by simp [alt,weights]⟩

def flip12 (b : ℕ → ℤ) (i : ℕ) : ℤ := if i = 6 then 12 else b i

theorem test8 : Test alt (back 2 (by decide)) (flip12 oct) 6 := by decide +kernel

theorem test9 : Test alt (front 1 (by decide)) (flip12 nonet) 6 := by decide +kernel

end Greedy.Twelve

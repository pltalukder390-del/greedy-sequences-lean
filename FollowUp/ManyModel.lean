module

public import FollowUp.TwelveResult

/-!
# An arbitrary family of tests with individual activation times
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

/-- Finiteness of the family is not needed to express the greedy conditions. -/
structure Generates (R : Set Form) (a : ℕ → ℤ) : Prop where
  first : a 0 = 1
  inc : StrictMono a
  accepts : ∀ n, 0 < n → ∀ F ∈ R, Allowed F a n (a n)
  least : ∀ i x, a i < x → (∀ F ∈ R, Allowed F a (i+1) x) → a (i+1) ≤ x

variable {R : Set Form} {a b : ℕ → ℤ} {F P : Form} {T U : Set ℤ} {h : ℤ}

theorem Generates.unique (r : Generates R a) (s : Generates R b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [r.first,s.first]
    | succ i =>
      have e := ih i (by omega)
      have rev := fun j hj => (ih j hj).symm
      exact le_antisymm
        (r.least i _ (e ▸ s.inc (show i < i+1 by omega))
          fun F hf => (s.accepts _ (by omega) F hf).transfer rev)
        (s.least i _ (e ▸ r.inc (show i < i+1 by omega))
          fun F hf => (r.accepts _ (by omega) F hf).transfer ih)

theorem Generates.pos (r : Generates R a) (i : ℕ) : 0 < a i :=
  lt_of_lt_of_le (by rw [r.first]; omega) (r.inc.monotone (Nat.zero_le i))

theorem Generates.omit (r : Generates R a) (mem : F ∈ R) (hd : 0 < F.d) (i : ℕ) :
    ¬ Occurs a (F.value a i) := by
  rintro ⟨j,e⟩
  have ok : F.Legal a i (a (i+F.d)) := r.accepts _ (by omega : 0 < i+F.d) F mem i rfl
  rcases lt_trichotomy j (i+F.d) with l|m|u
  · exact ok.2.2 _ l e.symm
  · subst j; exact ok.2.1 e.symm
  exact (r.accepts _ (by omega : 0 < j) F mem (j-F.d) (by omega)).1 i (by omega) e.symm

/-- h denotes the rule (-h,1+h). Hence h>0 is forward and h<-1 is backward. -/
abbrev Proper (h : ℤ) := -h ≠ 0 ∧ -h ≠ 1

def signedSet (T : Set ℤ) : Set Form :=
  {F | ∃ h ∈ T, ∃ e : Proper h, F = signed (-h) e}

def Presents (P : Form) (T : Set ℤ) (a : ℕ → ℤ) : Prop :=
  (∀ h ∈ T, Proper h) ∧ Generates (insert P (signedSet T)) a

/-- No subcollection obtained by dropping the positive rule or retaining a
strict subset of the signed rules still produces this enumeration. -/
def Minimal (P : Form) (T : Set ℤ) (a : ℕ → ℤ) : Prop :=
  Presents P T a ∧ ¬ Generates (signedSet T) a ∧
    ∀ U : Set ℤ, U ⊆ T → Presents P U a → T ⊆ U

def mark (a : ℕ → ℤ) (h : ℤ) (i : ℕ) :=
  a (i+1)+h*(a (i+1)-a i)

def Safe (a : ℕ → ℤ) (h : ℤ) := ∀ i, ¬ Occurs a (mark a h i)

theorem signed_mark (e : Proper h) (a : ℕ → ℤ) (i : ℕ) :
    (signed (-h) e).value a i = mark a h i := by
  obtain ⟨d,f,l⟩ := signed_coeff (-h) e
  rw [two_entries d,f,l,mark]
  ring

theorem Presents.safe (p : Presents P T a) (hh : h ∈ T) : Safe a h := by
  have e := p.1 h hh
  have mem : signed (-h) e ∈ insert P (signedSet T) :=
    Set.mem_insert_of_mem _ ⟨h,hh,e,rfl⟩
  intro i
  rw [← signed_mark e]
  exact p.2.omit mem (by rw [(signed_coeff (-h) e).1]; decide) i

end Greedy.Many

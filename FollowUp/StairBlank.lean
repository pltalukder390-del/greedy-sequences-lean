module

public import FollowUp.StairSquare

/-!
# A finite-state machine can move every empty aligned block near the origin
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Blank (P : ℕ → Prop) (w p : ℕ) := ∀ r < w, ¬P (w*p+r)

variable {σ : Type} {b k : ℕ} {P : ℕ → Prop}

theorem empty_transfer (h : 2 ≤ b) (D : DFA (Fin b) σ)
    (v : ∀ w, w ∈ D.accepts ↔ P (readDigits w))
    {p q : List (Fin b)} (same : D.eval p = D.eval q)
    (t : Blank P (b^k) (readDigits p)) : Blank P (b^k) (readDigits q) := by
  intro r l u
  obtain ⟨a,_,e⟩ := fixed_suffix h l
  apply t r l
  rw [← e q,← v,DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append] at u
  rw [← e p,← v,DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append]
  change D.evalFrom (D.eval p) a ∈ D.accept
  rw [same]
  exact u

theorem small_prefix (D : DFA (Fin b) σ) [Finite σ] :
    ∃ T : ℕ, ∀ p, ∃ q, readDigits q ≤ T ∧ D.eval p = D.eval q := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let rep (s : σ) := if t : ∃ q, D.eval q = s then t.choose else []
  refine ⟨∑ s : σ, readDigits (rep s),?_⟩
  intro p
  have e : ∃ q, D.eval q = D.eval p := ⟨p,rfl⟩
  refine ⟨rep (D.eval p),?_,?_⟩
  · exact single_le_sum (f := fun s => readDigits (rep s))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  unfold rep
  rw [dite_eq_left e]
  exact e.choose_spec.symm

theorem aligned (h : Automatic b P) :
    ∃ T, ∀ k p, Blank P (b^k) p → ∃ q ≤ T, Blank P (b^k) q := by
  obtain ⟨hb,σ,f,D,v⟩ := h
  let : Finite σ := f
  obtain ⟨T,t⟩ := small_prefix D
  refine ⟨T,?_⟩
  intro k p g
  obtain ⟨u,rfl⟩ := readDigits_surjective hb p
  obtain ⟨q,l,e⟩ := t u
  exact ⟨_,l,empty_transfer hb D v e g⟩

end Greedy.Stair

module

public import FollowUp.WideSound
public import Mathlib.Data.Nat.ModEq

/-!
# Separating reachable binary states by a quadratic recurrence
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- A polynomial in the two child values.
The factor two makes the residue modulo 2^(k+1) depend only on
the child residues modulo 2^k. -/
def blend (o : Bool) (x y : ℕ) := o.toNat + 2*(x + 11*y + y*y)

structure Fingerprint (a : ℕ → ℤ) (w : ℕ) (z : ℕ → ℕ) (o : ℕ → Bool) : Prop where
  take : ∀ n, o n=true ↔ Occurs a n
  recurrence : ∀ n, z n=blend (o n) (z (2*n+0)) (z (2*n+1)) % 2^w

namespace Fingerprint
variable {a : ℕ → ℤ} {w m : ℕ} {z : ℕ → ℕ} {o : ℕ → Bool} {σ : Type}
  {D : DFA (Fin 2) σ} {u v : List (Fin 2)}

theorem blend_step (k : ℕ) {x y x' y' : ℕ} {o o' : Bool} (e : o=o')
    (h : x ≡ x' [MOD 2^k]) (l : y ≡ y' [MOD 2^k]) :
    blend o x y ≡ blend o' x' y' [MOD 2^(k+1)] := by
  rw [e,pow_succ',blend,blend]
  exact (Nat.ModEq.refl _).add (((h.add (l.mul_left 11)).add (l.mul l)).mul_left' 2)

/-- No minimality algorithm is needed in the proof. Words ending in the same
state of any recognizer have matching residues at every certified depth. -/
theorem congruent (h : Fingerprint a w z o) (t : Lag.Reads D a) (e : D.eval u=D.eval v)
    (k : ℕ) (l : k≤w) : z (readDigits u) ≡ z (readDigits v) [MOD 2^k] := by
  induction k generalizing u v with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have g : o (readDigits u)=o (readDigits v) := by
      apply Bool.eq_iff_iff.mpr
      rw [h.take,h.take,←t,←t,DFA.mem_accepts,DFA.mem_accepts,e]
    have s (j : ℕ) (b : j<2) :
        z (2*readDigits u+j) ≡ z (2*readDigits v+j) [MOD 2^k] := by
      let d : Fin 2 := ⟨j,b⟩
      have w := ih (u:=u++[d]) (v:=v++[d])
        (by rw [DFA.eval_append_singleton,DFA.eval_append_singleton,e]) (by omega)
      rw [readDigits_append,readDigits_append] at w
      exact w
    have red (n : ℕ) : z n ≡ blend (o n) (z (2*n+0)) (z (2*n+1))
        [MOD 2^(k+1)] := by
      rw [h.recurrence n]
      exact (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 l)
    exact (red _).trans ((blend_step k g (s 0 (by decide)) (s 1 (by decide))).trans (red _).symm)

theorem same (h : Fingerprint a w z o) (t : Lag.Reads D a) (e : D.eval u=D.eval v) :
    z (readDigits u)=z (readDigits v) := by
  have b (n : ℕ) : z n<2^w := by rw [h.recurrence n]; exact Nat.mod_lt _ (by positivity)
  exact (h.congruent t e w le_rfl).eq_of_lt_of_lt (b _) (b _)

/-- A family of integers with pairwise different residues forces a family of
different reachable states, even for machines that distinguish leading zeros. -/
theorem lower (h : Fingerprint a w z o) (values : Fin m → ℕ)
    (sep : Function.Injective (z ∘ values)) (σ : Type) [Fintype σ]
    (D : DFA (Fin 2) σ) (t : Lag.Reads D a) : m ≤ Fintype.card σ := by
  have words (i : Fin m) : ∃ u : List (Fin 2), readDigits u=values i :=
    readDigits_surjective (by decide) _
  choose u hu using words
  have inj : Function.Injective (fun i => D.eval (u i)) := by
    intro i j e
    have r := h.same t (u:=u i) (v:=u j) e
    rw [hu,hu] at r
    exact sep r
  simpa using Fintype.card_le_of_injective _ inj

/-- It suffices to check a quotient of the state table, its surjectivity,
and a sorted list of residues satisfying the two-child recurrence. -/
theorem optimal (h : Fingerprint a w z o) (K : ℕ → Fin m)
    (cover : Function.Surjective K)
    (out : ∀ i j, K i=K j → o i=o j)
    (next : ∀ i j, K i=K j → ∀ r : Fin 2, K (2*i+r.val)=K (2*j+r.val))
    (apart : ∀ i j, z i=z j → K i=K j) : Lag.Minimal a 2 m := by
  constructor
  · obtain ⟨rep,D,hr,he,ha⟩ := machine_of_key K (fun n => Occurs a n) next
    refine ⟨Fin m,inferInstance,D,Fintype.card_fin _,fun ds => ?_⟩
    rw [DFA.mem_accepts,he,ha,←h.take,←h.take,out _ _ (hr _)]
  choose r er using cover
  apply h.lower r
  intro i j e
  have f := apart (r i) (r j) e
  rwa [er,er] at f

end Fingerprint

end Greedy.DyadicPair

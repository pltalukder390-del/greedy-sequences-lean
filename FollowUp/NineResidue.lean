module

public import FollowUp.NineScan
public import Mathlib.Data.Nat.ModEq

/-!
# A short arithmetic witness for inequivalence of ternary states
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- A weighted combination of the three child values.
The factor two makes the residue modulo 2^(k+1) depend only on
the child residues modulo 2^k. -/
def mix (o : Bool) (x y z : ℕ) := o.toNat + 2*(x + 11*y + 31*z)

structure Residues (a : ℕ → ℤ) (w : ℕ) (z : ℕ → ℕ) (o : ℕ → Bool) : Prop where
  take : ∀ n, o n=true ↔ Occurs a n
  recurrence : ∀ n, z n=mix (o n) (z (3*n+0)) (z (3*n+1)) (z (3*n+2)) % 2^w

namespace Residues
variable {a : ℕ → ℤ} {w : ℕ} {z : ℕ → ℕ} {o : ℕ → Bool} {σ : Type}
  {D : DFA (Fin 3) σ} {u v : List (Fin 3)}

theorem mix_step (k : ℕ) {x y z x' y' z' : ℕ} {o o' : Bool} (e : o=o')
    (h : x ≡ x' [MOD 2^k]) (l : y ≡ y' [MOD 2^k]) (r : z ≡ z' [MOD 2^k]) :
    mix o x y z ≡ mix o' x' y' z' [MOD 2^(k+1)] := by
  rw [e,pow_succ',mix,mix]
  exact (Nat.ModEq.refl _).add (((h.add (l.mul_left 11)).add (r.mul_left 31)).mul_left' 2)

/-- No minimality algorithm is needed in the proof. Words ending in the same
state of any recognizer have matching residues at every certified depth. -/
theorem congruent (h : Residues a w z o) (t : Lag.Reads D a) (e : D.eval u=D.eval v)
    (k : ℕ) (l : k≤w) : z (readDigits u) ≡ z (readDigits v) [MOD 2^k] := by
  induction k generalizing u v with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have g : o (readDigits u)=o (readDigits v) := by
      apply Bool.eq_iff_iff.mpr
      rw [h.take,h.take,←t,←t,DFA.mem_accepts,DFA.mem_accepts,e]
    have s (j : ℕ) (b : j<3) :
        z (3*readDigits u+j) ≡ z (3*readDigits v+j) [MOD 2^k] := by
      let d : Fin 3 := ⟨j,b⟩
      have w := ih (u:=u++[d]) (v:=v++[d])
        (by rw [DFA.eval_append_singleton,DFA.eval_append_singleton,e]) (by omega)
      rw [readDigits_append,readDigits_append] at w
      exact w
    have red (n : ℕ) : z n ≡ mix (o n) (z (3*n+0)) (z (3*n+1)) (z (3*n+2))
        [MOD 2^(k+1)] := by
      rw [h.recurrence n]
      exact (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 l)
    exact (red _).trans ((mix_step k g (s 0 (by decide)) (s 1 (by decide))
      (s 2 (by decide))).trans (red _).symm)

theorem same (h : Residues a w z o) (t : Lag.Reads D a) (e : D.eval u=D.eval v) :
    z (readDigits u)=z (readDigits v) := by
  have b (n : ℕ) : z n<2^w := by rw [h.recurrence n]; exact Nat.mod_lt _ (by positivity)
  exact (h.congruent t e w le_rfl).eq_of_lt_of_lt (b _) (b _)

end Residues

end Greedy.Ternary

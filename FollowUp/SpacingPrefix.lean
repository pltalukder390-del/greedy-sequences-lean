module

public import FollowUp.SpacingRun

/-!
# From a finite list of greedy tests to a certified infinite-run prefix
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def Tested (L : List Form) (b : ℕ → ℤ) (n : ℕ) :=
  b 0 = 1 ∧ ∀ i < n,
    b i < b (i+1) ∧ Clear L b (i+1) (b (i+1)) ∧
    ∀ s < (b (i+1)-b i).toNat, 0 < s → ¬Clear L b (i+1) (b i+s)

instance (L : List Form) (b : ℕ → ℤ) (n : ℕ) : Decidable (Tested L b n) := by
  unfold Tested
  infer_instance

variable {L : List Form} {a b : ℕ → ℤ} {n : ℕ}

theorem tested_prefix (p : ∀ F ∈ L, Positive F) (r : Generates {F | F ∈ L} a)
    (bnd : Tested L b n) (j : ℕ) (hj : j ≤ n) : a j = b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [r.first,bnd.1]
    | succ i =>
      obtain ⟨lo,c,g⟩ := bnd.2 i (by omega)
      have eq (j : ℕ) (l : j < i+1) := ih j l (by omega)
      have prev := eq i (by omega)
      have rev := fun j hj => (eq j hj).symm
      have low : a i < b (i+1) := by omega
      have le := r.least i _ low ((c.transfer rev).allowed p r.inc r.pos low)
      apply le_antisymm le
      by_contra! lt
      have inc := r.inc (show i < i+1 by omega)
      have ca : Clear L a (i+1) (a (i+1)) := clear_iff.mpr fun F m =>
        ((Coincidence.positive_forward (p F m)).allowed r.inc r.pos inc).mp
          (r.accepts _ (by omega) F m)
      apply g (a (i+1)-b i).toNat (by omega) (by omega)
      rw [show b i+↑(a (i+1)-b i).toNat = a (i+1) by omega]
      exact ca.transfer eq

def vector (v : List ℕ) : Form where
  d := v.length
  c i := ↑(v[i]?.getD 0)
  last := 1
  last_ne := by decide

def row (v : List ℤ) (i : ℕ) : ℤ := v[i]?.getD 0

theorem vector_pos (v : List ℕ) (l : 0 < v.length) (first : 0 < (v[0]?.getD 0)) :
    Positive (vector v) := by
  refine ⟨l,by simp [vector,first],by simp [vector],?_⟩
  intro j _
  simp [vector]

end Greedy.Spacing

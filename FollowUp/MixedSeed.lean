module

public import FollowUp.MixedSound
public import FollowUp.MixedData.Table
public import FollowUp.MixedData.Witness

/-!
# The finite walk required to initiate the induction
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

namespace Data

theorem start_one : G.start=1 := by decide +kernel

noncomputable def seedTest (j : ℕ) := decide (G.Edge (j+1) (A.dist (j+1)) (j+1+1))

theorem seed_edges : Ternary.Holds seedTest 0 24 :=
  Ternary.Holds.checked (by decide +kernel)

theorem begin_walk {a : ℕ → ℤ} (r : Pathway a) (j : ℕ) (hj : j≤24) :
    G.Walk a (j+1) (j+1) := by
  induction j with
  | zero => simpa only [start_one] using (Board.Walk.base (B:=G) (a:=a))
  | succ j ih =>
    have h : G.Edge (j+1) (A.dist (j+1)) (j+1+1) :=
      of_decide_eq_true (seed_edges j (Nat.zero_le _) hj)
    apply (ih (by omega)).step _ h
    have l := r.inc (show j+1<j+1+1 by omega)
    have u := (genuine.correct r (j+1) (by omega)).1
    have v := (genuine.correct r (j+1+1) (by omega)).1
    unfold PrefixData.dist
    omega

theorem prepared {a : ℕ → ℤ} (r : Pathway a) : G.Seed a := by
  refine ⟨?_,?_,begin_walk r 24 le_rfl⟩
  · rw [(genuine.correct r 1 (by decide)).1]; decide +kernel
  rw [(genuine.correct r 2 (by decide)).1]; decide +kernel

end Data

end Greedy.Mixed.Exact

module

public import FollowUp.AscentStep

/-!
# The last full top copy before a second phase intervenes
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h r t I k m : ℕ} {a b : ℕ → ℕ}

def LastTop (s : ℕ) (b a : ℕ → ℕ) (I r t k m : ℕ) :=
  Climb s b a I r t k m ∧ visit s b I t ≤ visit s b (k+m) r

theorem Lead.last_top (u : Lead s d h b a I r t) :
    ∃ k m, LastTop s b a I r t k m := by
  have go (n : ℕ) (w : ∃ k m, Climb s b a I r t k m ∧
      visit s b I t - visit s b k r = n) : ∃ k m, LastTop s b a I r t k m := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨k,m,v,e⟩ := w
      rcases lt_or_ge (visit s b (k+m) r) (visit s b I t) with l|l
      · have len := v.long u
        have left := v.above u
        have g := visit_strict u.top (b := b) (i := k) (j := k+m)
          (by rw [u.high]; omega) (by omega)
        exact ih (visit s b I t-visit s b (k+m) r) (by omega)
          ⟨_,_,v.step u l,rfl⟩
      exact ⟨_,_,v,l⟩
  exact go _ ⟨_,_,u.root,rfl⟩

theorem LastTop.bounds (e : LastTop s b a I r t k m) (u : Lead s d h b a I r t)
    (bd : Bounded a) :
    m+1 ≤ critical s d ∧ visit s b I t-visit s b k r+1 ≤ critical s d := by
  have v := e.1
  have l := v.base
  have g := u.bound bd l
  have q := u.bound bd (show I ≤ k+m by omega)
  have z := v.wall u e.2 le_rfl
  have c : h ≤ a (k+m) := u.origin ▸ u.run.inc.monotone (Nat.zero_le (k+m))
  have b0 := u.run.partition.wall c (v.after u).1 z
  have := v.value
  omega

end Greedy.Stair

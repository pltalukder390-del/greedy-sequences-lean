module

public import FollowUp.AscentFirst

/-!
# Inductive data for the initial chain of top copies
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

/-- Before the first step coming from another phase, an input gap and
its top copy end at neighboring values. -/
structure Climb (s : ℕ) (b a : ℕ → ℕ) (I r t k m : ℕ) : Prop where
  base : I ≤ k
  early : visit s b k r < visit s b I t
  slope : m = (s-1)*(k-I)+(visit s b I r+1)
  value : gap a k = m+1
  edge : holes s b a (visit s b k r)+1 = a (k+1)
  preceding : ∀ j < k, k ≤ j+b t+1 → gap a j = 1

variable {s d h r t I j k m : ℕ} {a b : ℕ → ℕ}

theorem Lead.root (u : Lead s d h b a I r t) :
    Climb s b a I r t I (visit s b I r+1) := by
  exact ⟨le_rfl,u.early,by simp,u.root_gap.1,u.root_gap.2,
    fun j l _ => u.beginRun.inside (Nat.zero_le j) (by omega)⟩

theorem Climb.long (v : Climb s b a I r t k m) (u : Lead s d h b a I r t) :
    b t+2 ≤ m := by
  rw [v.slope]
  exact u.root_long.trans (Nat.le_add_left _ _)

theorem Climb.above (v : Climb s b a I r t k m) (u : Lead s d h b a I r t) :
    d < k := u.left.trans_le v.base

theorem Climb.after (v : Climb s b a I r t k m) (u : Lead s d h b a I r t) :
    holes s b a (visit s b k r+1) = a (k+m)+1 ∧
    ∀ j, k < j → j < k+m → gap a j = 1 := by
  have z := u.run.partition.rise.monotone (Nat.zero_le (visit s b k r))
  have first := u.first
  have sz := v.long u
  have l := u.run.visit_gap u.top (i := k) (by rw [u.high]; exact (v.above u).le)
  exact u.run.partition.filled (by omega) v.edge (l.trans v.value) (by omega)

theorem Climb.unit (v : Climb s b a I r t k m) (u : Lead s d h b a I r t)
    (l : visit s b k r < j) (hi : j < visit s b (k+m) r)
    (e : j < visit s b I t) : gap (holes s b a) j = 1 := by
  by_contra ne
  obtain ⟨i,_,eq,g⟩ := u.only_top e ne
  apply g
  apply (v.after u).2
  · by_contra! bad
    have := visit_mono s r b bad
    omega
  by_contra! bad
  have := visit_mono s r b bad
  omega

end Greedy.Stair

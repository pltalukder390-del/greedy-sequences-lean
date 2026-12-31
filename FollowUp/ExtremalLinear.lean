module

public import FollowUp.ExtremalTheorem
public import FollowUp.WeightedScores

/-!
# The extremal theorem for all nonnegative integral linear rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Several

variable {F G : Form} {a b : ℕ → ℤ} {N x : ℕ}

def linear (p : Rule F) : Window where
  d := F.d
  out := F.value
  later h i := p.forward.above _ h.pos i _ (h.pos _)
  increasing h := p.ordered h.inc
  mono := by
    intro a b _ _ i j _ le
    exact Weighted.score_mono (v := fun k => a (i+k)) (w := fun k => b (j+k)) p le

theorem linear_valid (h : Run F G a) (p : Rule F) (N : ℕ) : Valid (linear p) a N :=
  ⟨⟨h.pos,h.inc⟩,fun i j _ => h.avoids p.wide j i⟩

theorem linear_complete (h : Run F F a) (p : Rule F) : Complete (linear p) a := by
  refine ⟨⟨h.pos,h.inc⟩,?_⟩
  intro z pos
  rw [h.hole p.forward p.forward pos,or_self]
  rfl

theorem linear_agree (h : Run F F a) (p : Rule F) : a=(linear p).seq :=
  (linear_complete h p).unique (linear p).complete

theorem linear_maximum (p : Rule F) (N : ℕ) :
    IsGreatest {m : ℕ | ∃ a, Ordered a ∧
      (∀ i j, a i ≤ N → F.value a j ≠ a i) ∧ rank a N=m}
      (rank (sequence F F) N) := by
  have c := linear_complete (exists_run p.forward p.forward) p
  refine ⟨⟨_,c.toOrdered,(c.valid N).avoid,rfl⟩,?_⟩
  rintro _ ⟨a,h,e,rfl⟩
  exact (optimal ⟨h,e⟩ c le_rfl).1

theorem add_rule (h : Run F G a) (q : Run F F b) (p : Rule F) (n : ℕ) :
    b n ≤ a n ∧ rank a n ≤ rank b n := by
  have c := linear_complete q p
  exact ⟨lower_term (linear_valid h p _) c (Int.self_le_toNat (a n)),
    (optimal (linear_valid h p n) c le_rfl).1⟩

end Greedy.Extremal

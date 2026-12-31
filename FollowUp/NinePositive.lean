module

public import FollowUp.NinePrior

/-!
# Positive windows have to straddle a prescribed cut
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {n j k m : ℕ}

theorem positive_trial (h : Trace p s) (k : ℕ) {x : ℤ} (l : 0<x) :
    x < p.first.trial (listOf s) k x := by
  have := h.pos k
  have := h.pos (k+1)
  cases e : p.pos <;>
    simp only [Spec.first,e,trial2,trial3,listOf] <;> omega

theorem positive_value (h : Trace p s) (k : ℕ) :
    listOf s (k+p.first.d) < p.first.value (listOf s) k :=
  h.positive_trial _ (by unfold listOf; exact_mod_cast h.pos _)

theorem positive (h : Trace p s) (b : Prior s m n) :
    Allowed p.first (listOf s) m n ↔ ¬∃ j, p.first.value (listOf s) j=n := by
  constructor
  · rintro ok ⟨j,e⟩
    have w := h.positive_value j
    rw [e] at w
    have t := (b.below _).mp (Nat.cast_lt.mp w)
    exact (ok (m-p.first.d) (by omega)).1 j (by omega) e
  intro f k e
  have t := h.positive_trial k (show 0<(n:ℤ) by exact_mod_cast b.pos)
  refine ⟨fun j _ v => f ⟨j,v⟩,t.ne',?_⟩
  intro i u
  have w := (b.below i).mpr (by omega)
  exact ne_of_gt (lt_trans (show listOf s i<(n:ℤ) by unfold listOf; exact_mod_cast w) t)

theorem span (h : Trace p s) (k : ℕ) :
    3*listOf s k < p.first.value (listOf s) k ∧
    p.first.value (listOf s) k < 3*listOf s (k+p.first.d) := by
  have t := h.order (lt_add_one k)
  have v := h.order (show k+1<k+2 by omega)
  cases e : p.pos <;>
    simp only [Form.value,Spec.first,e,trial2,trial3,listOf] <;>
    simp only [two,three] <;> omega

theorem straddle (h : Trace p s) (l : j<3)
    (e : p.first.value (listOf s) k=↑(3*n+j)) :
    term s k≤n ∧ n<term s (k+p.first.d) := by
  have t := h.span k
  rw [e] at t
  unfold listOf at t
  omega

end Trace

end Greedy.Ternary

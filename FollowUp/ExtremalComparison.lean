module

public import FollowUp.ExtremalWindows

/-!
# Two-sided comparison for the same window

Only exceptional omissions on which the two sequences disagree enter
the inequalities. No assumption on the shape of their sets of terms.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

variable {w : Window} {a b : ℕ → ℤ} {x N n : ℕ}

theorem compare_both (p : Valid w a N) (q : Valid w b N) (le : x ≤ N) :
    rank a x ≤ rank b x + excess w b a x ∧
    rank b x ≤ rank a x + excess w a b x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have l : rank (w.out a) x ≤ rank (w.out b) x + excess w b a x :=
      w.transfer p.toOrdered q.toOrdered fun y lt =>
        ((ih y lt (by omega)).1).trans
          (Nat.add_le_add_left (excess_mono q.toOrdered p.toOrdered w lt.le) _)
    have r : rank (w.out b) x ≤ rank (w.out a) x + excess w a b x :=
      w.transfer q.toOrdered p.toOrdered fun y lt =>
        ((ih y lt (by omega)).2).trans
          (Nat.add_le_add_left (excess_mono p.toOrdered q.toOrdered w lt.le) _)
    have := p.balance q le
    omega

theorem compare_outputs (p : Valid w a N) (q : Valid w b N) (le : x ≤ N) :
    rank (w.out a) x ≤ rank (w.out b) x + excess w b a x := by
  apply w.transfer p.toOrdered q.toOrdered
  intro y lt
  exact (compare_both p q (show y ≤ N by omega)).1.trans
    (Nat.add_le_add_left (excess_mono q.toOrdered p.toOrdered w lt.le) _)

theorem compare_terms (p : Valid w a N) (q : Valid w b N) (within : a n ≤ N) :
    b (n-excess w b a (a n).toNat) ≤ a n ∨ n < excess w b a (a n).toNat := by
  have hn := p.pos n
  have h := (compare_both p q (show (a n).toNat ≤ N by omega)).1
  have := p.toOrdered.lt_rank.mpr (show a n ≤ ↑(a n).toNat by omega)
  by_cases gt : n < excess w b a (a n).toNat
  · exact Or.inr gt
  have e := q.toOrdered.lt_rank.mp (show n-excess w b a (a n).toNat < rank b (a n).toNat
    by omega)
  exact Or.inl (by omega)

theorem optimal (p : Valid w a N) (q : Complete w b) (le : x ≤ N) :
    rank a x ≤ rank b x ∧
    rank b x ≤ rank a x + (exceptions w a x).card := by
  have h := compare_both p (q.valid N) le
  simpa only [excess,q.empty,empty_sdiff,sdiff_empty,card_empty,add_zero] using h

theorem optimal_outputs (p : Valid w a N) (q : Complete w b) (le : x ≤ N) :
    rank (w.out a) x ≤ rank (w.out b) x := by
  simpa only [excess,q.empty,empty_sdiff,card_empty,add_zero] using
    compare_outputs p (q.valid N) le

theorem lower_term (p : Valid w a N) (q : Complete w b) (within : a n ≤ N) :
    b n ≤ a n := by
  simpa [excess,q.empty] using compare_terms p (q.valid N) within

theorem upper_term (p : Valid w a N) (q : Complete w b) (within : a n ≤ N) :
    a n ≤ b (n+(exceptions w a (a n).toNat).card) := by
  let k := (exceptions w a (a n).toNat).card
  by_contra! bad
  let v := b (n+k)
  have pos : 0 < v := q.pos _
  have low : v < a n := bad
  have many := q.toOrdered.lt_rank.mpr (show b (n+k) ≤ ↑v.toNat by exact Int.self_le_toNat _)
  have small : rank a v.toNat ≤ n := by
    by_contra! t
    have := p.toOrdered.lt_rank.mp t
    omega
  have := (optimal p q (show v.toNat ≤ N by omega)).2
  have few : (exceptions w a v.toNat).card ≤ k :=
    card_le_card (exceptions_mono p.toOrdered (by omega : v.toNat ≤ (a n).toNat))
  omega

theorem interlacing (p : Valid w a N) (q : Complete w b) (within : a n ≤ N) :
    b n ≤ a n ∧ a n ≤ b (n+(exceptions w a (a n).toNat).card) :=
  ⟨lower_term p q within,upper_term p q within⟩

theorem Complete.unique (p : Complete w a) (q : Complete w b) : a=b := by
  funext n
  exact le_antisymm (lower_term (q.valid (b n).toNat) p (Int.self_le_toNat _))
    (lower_term (p.valid (a n).toNat) q (Int.self_le_toNat _))

end Greedy.Extremal

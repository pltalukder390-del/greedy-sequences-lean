module

public import FollowUp.UpperLogic

/-!
# Local clauses for disjointness, holes and witnesses
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

/-- Every case expands to a true disjunction. An invalid request contributes a tautology. -/
inductive PairRule where
  | disjoint (r s : ℕ)
  | missing (r s : ℕ)
  | point (r s d i : ℕ)
  | near (r s i : ℕ)
  | close (r s t : ℕ)
deriving Repr

def PairRule.line : PairRule → Line
  | .disjoint r s => [(.mem r s,false),(.force r s,false)]
  | .missing r s => [(.mem r s,true),(.force r s,true),(.hole r s,true)]
  | .point r s d i =>
      if i = (s-d)/2 ∨ i = (s+d)/2 then [(.gap r s d,false),(.mem r i,true)]
      else if (s-d)/2 < i ∧ i < (s+d)/2 then [(.gap r s d,false),(.mem r i,false)]
      else fallback
  | .near r s i =>
      if delta s (2*i) ≤ s then
        (.force (2*r) s,false) :: (.mem r i,false) :: witnesses r s (delta s (2*i))
      else fallback
  | .close r s t =>
      if s ≠ t ∧ delta s t - 1 ≤ s then
        (.force (2*r) s,false) :: (.force (2*r) t,false) :: witnesses r s (delta s t - 1)
      else fallback

variable {A : Finset ℕ} {c : Test} {u : ℕ}

theorem PairRule.valid (f : Free A) (p : PairRule) : Holds (meaning A c u) p.line := by
  cases p with
  | disjoint r s =>
    simp only [line,holds_neg,holds_nil,or_false,meaning]
    exact or_iff_not_imp_left.mpr fun h g => g.absent f (not_not.mp h)
  | missing r s =>
    simp only [line,holds_pos,holds_nil,or_false,meaning,Hole]
    exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun g => ⟨h,g⟩
  | point r s d i =>
    rw [line]
    split
    · next e =>
      simp only [holds_neg,holds_pos,holds_nil,or_false,meaning]
      apply or_iff_not_imp_left.mpr
      intro h
      rcases e with e | e
      · rw [e]; exact (not_not.mp h).left
      · rw [e]; exact (not_not.mp h).right
    · split
      · next inside =>
        simp only [holds_neg,holds_nil,or_false,meaning,Realizes]
        exact or_iff_not_imp_left.mpr fun h a => by
          have := (not_not.mp h).clear _ a
          omega
      · exact holds_fallback _
  | near r s i =>
    rw [line]
    split
    · next g =>
      simp only [holds_neg,holds_witnesses,meaning,Nat.mul_assoc]
      exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun a =>
        Forced.member (not_not.mp h) (not_not.mp a) g
    · exact holds_fallback _
  | close r s t =>
    rw [line]
    split
    · next g =>
      simp only [holds_neg,holds_witnesses,meaning,Nat.mul_assoc]
      exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun a =>
        Forced.neighbor (not_not.mp h) (not_not.mp a) g.1 g.2
    · exact holds_fallback _

end Greedy.Upper

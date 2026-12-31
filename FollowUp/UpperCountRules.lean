module

public import FollowUp.UpperLogic

/-!
# A forward-only count with caps at every even width
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

inductive CountRule where
  | keep (j b n : ℕ)
  | increment (j b i k : ℕ)
  | overflow (j b i w : ℕ)
deriving Repr

def chargePremises (j b i : ℕ) : Line :=
  requireCount j b ++ [(.hole (2*row i) (offset i),false)]

def CountRule.line (c : Test) : CountRule → Line
  | .keep j b n => if j ≤ n then [(.count j b,false),(.count n b,true)] else fallback
  | .increment j b i k =>
      if j ≤ i ∧ k ≤ b + price c i then
        chargePremises j b i ++ [(.count (i+1) k,true)]
      else fallback
  | .overflow j b i w =>
      if j ≤ i ∧ w ≤ c.width ∧ w%2 = 0 ∧ i < 20*w ∧
          c.numerator*w ≤ c.denominator*(b + price c i) then chargePremises j b i
      else fallback

variable {A : Finset ℕ} {c : Test} {u : ℕ}

theorem charge_spec {j b i : ℕ} (le : j ≤ i)
    (h : ¬ Holds (meaning A c u) (chargePremises j b i)) :
    b + price c i ≤ bill A c u (i+1) := by
  rw [chargePremises,holds_append,not_or] at h
  have m : Hole A (site u i) := by simpa [meaning,site] using h.2
  rw [bill_step c m]
  exact Nat.add_le_add_right ((requireCount_spec h.1).trans (bill_mono A c u le)) _

theorem CountRule.valid (bad : Failure A c u) (p : CountRule) :
    Holds (meaning A c u) (p.line c) := by
  cases p with
  | keep j b n =>
    rw [line]
    split
    · next le =>
      simp only [holds_neg,holds_pos,holds_nil,or_false,meaning]
      exact or_iff_not_imp_left.mpr fun h => (not_not.mp h).trans (bill_mono A c u le)
    · exact holds_fallback _
  | increment j b i k =>
    rw [line]
    split
    · next h =>
      rw [holds_append]
      exact or_iff_not_imp_left.mpr fun g => holds_pos.mpr (.inl (h.2.trans (charge_spec h.1 g)))
    · exact holds_fallback _
  | overflow j b i w =>
    rw [line]
    split
    · next h =>
      obtain ⟨le,bd,even,lt,cut⟩ := h
      by_contra miss
      have m := (charge_spec le miss).trans (bill_mono A c u lt)
      have p := bad.misses w (by omega) bd even
      exact (Nat.not_le_of_gt p) (cut.trans (Nat.mul_le_mul_left _ m))
    · exact holds_fallback _

end Greedy.Upper

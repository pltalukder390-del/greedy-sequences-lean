import Conjectures
/-!
A worked application of paper 01 to Appendix A.2, questions 1 and 6.
Here the tentative output x + x + t * (x - a i) always exceeds x.
The interval lemma can be used from the first step with B = 1, without
waiting for the general starting index. The resulting bounds are sufficient
bounds and do not purport to give the optimum.

Run with lake env lean -DwarningAsError=true examples/Pairs.lean
-/

namespace PairDemo
open Greedy

def pair (t : ℕ) : Form where
  d := 1
  c _ := -(t : ℤ)
  last := (t : ℤ) + 2
  last_ne := by omega

theorem solve (t : ℕ) :
    (pair t).Run (pair t).compute ∧
    Automatic 2 (fun n => Occurs (pair t).compute n) ∧
    ∀ i, (pair t).compute (i+1) - (pair t).compute i ≤ (pair t).cutoff 1 + 1 := by
  let a := (pair t).compute
  have h : (pair t).Run a :=
    Form.survives_of_last _ (by change (t : ℤ) + 2 ≠ 1; omega)
  have hs : (pair t).slope = 2 := by simp [Form.slope, pair]
  have aut := Form.automatic h hs.ge
  rw [hs] at aut
  refine ⟨h, aut, ?_⟩
  change ∀ i, a (i+1) - a i ≤ (pair t).cutoff 1 + 1
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨x,lo,hi,old⟩ := Form.free_point h.inc hs.ge
      (B := 1) (L := (pair t).cutoff 1 + 1) (by decide) (by omega) i (a i)
      (fun j hj => by change j+1 < i+1 at hj; rw [one_mul]; exact ih j (by omega))
    have high : x < (pair t).trial a i x := by
      simp only [Form.trial, pair, Finset.sum_range_one, Nat.add_zero]
      nlinarith [h.pos i, mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.mpr lo.le)]
    have ok : (pair t).Legal a i x := by
      refine ⟨old, high.ne', fun j hj => ?_⟩
      change j < i+1 at hj
      exact ((h.inc.monotone (show j ≤ i by omega)).trans_lt (lo.trans high)).ne'
    have upper : a (i+1) ≤ x := h.least i x (by simpa [pair] using lo) ok
    omega

example : (pair 7).cutoff 1 + 1 = 8969 := by decide
example : (pair 9).cutoff 1 + 1 = 13769 := by decide

example : ∃ a, (pair 7).Run a ∧ Automatic 2 (fun n => Occurs a n) ∧
    ∀ i, a (i+1) - a i ≤ 8969 :=
  ⟨(pair 7).compute, solve 7⟩

example : ∃ a, (pair 9).Run a ∧ Automatic 2 (fun n => Occurs a n) ∧
    ∀ i, a (i+1) - a i ≤ 13769 :=
  ⟨(pair 9).compute, solve 9⟩

#check solve
#print axioms solve
end PairDemo

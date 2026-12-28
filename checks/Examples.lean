import Conjectures

/-! Executable sanity checks. No theorem in the library imports this file. -/
open Greedy Greedy.Dyadic

private def signed : Form where
  d := 3
  c i := if i = 0 then 1 else if i = 1 then -2 else 2
  last := 1
  last_ne := by decide

private def dies : Form where
  d := 3
  c i := if i = 0 then 3 else if i = 1 then 0 else -1
  last := 1
  last_ne := by decide

#guard signed.table 20 ==
  #[1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 26, 28]
#guard signed.startIndex == 21788650
#guard signed.gapBound == 174309200
#guard signed.cutoff 1 == 11624
#guard dies.trial dies.compute 0 0 == 0
#guard G 2 == [1,1,3,1,1,3,2]
#guard G 3 == rep [1,1,1,1,1,1,7] 4 ++ rep [1,1,2,1,1,3,1,3] 2 ++ [2,2,2]
#guard (G 4).length == 227
#guard (G 4).sum == 420
#guard AP.triple.form.table 15 ==
  #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17]
#guard (AP.two 4 (by decide)).form.table 16 ==
  #[1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 15, 16, 18, 19, 21, 22]

example {a : ℕ → ℤ} (ha : AP.triple.form.Run a) (i : ℕ) :
    3 ≤ a i + a (i+3) + a (i+6) - 4*((i : ℤ) + 1) ∧
    a i + a (i+3) + a (i+6) - 4*((i : ℤ) + 1) ≤ 8 := by
  simpa only [AP.triple_value] using
    (AP.counterexample_2_20_b.2.2.2.2 a ha).2.1 i

example : ¬ ∃ a, dies.Run a := by
  rintro ⟨a,ha⟩
  have bad := (ha.accepts 0).2.1
  have h0 : a 0 = 1 := ha.init 0 (by decide)
  have h2 : a 2 = 3 := ha.init 2 (by decide)
  apply bad
  simp [Form.trial, dies, Finset.sum_range_succ, h0, h2]

example {a : ℕ → ℤ} (ha : (form 3 (by decide)).Run a) (i : ℕ) :
    a (i+47) = a i + 84 := by
  have h := ((conjecture_6_11 (e := 3) (by decide)).2.2.2.2 a ha).2.1 i
  exact h

/- Large indices use the proved transducer. The proof never invokes these tests. -/
#guard (AP.two 36 (by decide)).evalTerm (10^30) == 1499999999999999999999999999985
#guard (AP.two 36 (by decide)).evalDelta 37 == 18
#guard AP.triple.evalBias 7 == 3
#guard AP.triple.evalBias 1 == 8
#guard AP.triple.evalDelta 0 == 0
#guard AP.triple.evalBias 0 == 0
#guard (AP.two 1 (by decide)).evalDelta (3^24 + 1) == 0
#guard AP.triple.evalTerm (10^30) == 1333333333333333333333333333331
#guard Jump.form.table 35 == Jump.seed
#guard Orbit.periodSpan 2 == (2,3)
#guard Orbit.periodSpan 9 == (28,73)
#guard Orbit.periodSpan 15 == (16384,32767)
#guard Orbit.periodSpan 32 == (242,1023)
#guard Orbit.periodSpan 33 == (244,1057)
#guard (Orbit.atTime 4 4) == [4]
#guard (Orbit.atTime 4 5) == [1,1,1,1]

example {a : ℕ → ℤ} (h : Jump.form.Run a) : a 602 - a 601 = 225 := by
  obtain ⟨n,_,hi,_,hg⟩ := Jump.jumps h 2
  norm_num at hi hg
  have hn : n = 602 := by omega
  subst n
  exact hg

private def negative : Form where
  d := 2
  c i := if i = 0 then -5 else 1
  last := 3
  last_ne := by decide

#guard negative.table 12 == #[1,2,3,4,7,8,9,12,13,14,15,16]
#guard negative.survives
#guard Nonpositive.sample.checkZero 0 8
#guard !(Nonpositive.sample.checkZero 0 7)
#guard Nonpositive.sample.verifyCycle #[1,2,3,5,7,8,11,14,19,20,21] 0 8
#guard !Nonpositive.sample.verifyCycle #[1,2,3,5,7,8,11,14,18,20,21] 0 8
#guard Hidden.form.table 24 ==
  #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26]
#guard Hidden.lit (Hidden.Q 80) == false
#guard Hidden.lit (Hidden.Q 81)
#guard (Spectral.pair 2 (by decide)).table 12 == #[1,2,3,4,5,7,8,9,11,12,13,15]

example {a : ℕ → ℤ} (h : (Spectral.pair 2 (by decide)).Run a) : ¬ Regular 4 a :=
  Spectral.nonregular h (c := 0) (fun _ => rfl)

example {a : ℕ → ℤ} (h : Index.form.Run a) : ¬ Regular 2 a :=
  Index.nonregular h (c := 0) (fun _ => rfl)

#guard Index.term 1 == 1
#guard Index.term 7 == 8
#guard Index.term 1000 == 1411
#guard Index.term (10^100) ==
  13333333333333333384482017099203116119180235021534997140110214554746381921982668876090348222095304979

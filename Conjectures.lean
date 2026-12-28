module

public import Conjectures.Greedy.Automatic
public import Conjectures.Greedy.Survival
public import Conjectures.Dyadic.Theorem
public import Conjectures.Progressions.Theorem
public import Conjectures.Unit.Theorem
public import Conjectures.Pascal.Theorem
public import Conjectures.Orbit.Frequencies
public import Conjectures.Jump.Density
public import Conjectures.Jump.Nonautomatic
public import Conjectures.Nonpositive.Theorem
public import Conjectures.Nonpositive.Example
public import Conjectures.Nonpositive.Prefix
public import Conjectures.Spectral.Theorem
public import Conjectures.Spectral.Upper
public import Conjectures.Hidden.Theorem
public import Conjectures.Windows.Reversal
public import Conjectures.Traps.Examples
public import Conjectures.Traps.Census
public import Conjectures.Positive.Theorem
public import Conjectures.Index.Theorem
public import Conjectures.Index.Minimal
public import Conjectures.Index.Rate
public import Conjectures.Index.Select

/-!
# Results on greedy sequences avoiding a linear form

* Greedy.Form.bounded_gaps (Conjecture 1.17)
* Greedy.Form.automatic (Conjecture 1.18)
* Greedy.Dyadic.conjecture_6_11 (Conjecture 6.11)
* Greedy.AP.conjecture_1_21 (Conjecture 1.21)
* Greedy.AP.conjecture_2_20_a (Conjecture 2.20(a))
* Greedy.AP.counterexample_2_20_b (refutation of Conjecture 2.20(b))
* Greedy.AP.conjecture_1_24 (both clauses, one previously known)
* Greedy.Form.unit_periodic (two sufficient hypotheses at slope one)
* Greedy.Form.unit_pairs (all two-term expressions at slope one)
* Greedy.Orbit.periodSpan_correct (every backward pair, least period)
* Greedy.Orbit.periodSpan_bound (sharp span bound and equality criterion)
* Greedy.Orbit.gap_frequencies (identity between the two parities)
* Greedy.Pascal.exact_grid (two closed families of backward periods)
* Greedy.Jump.counterexample_1_20 (refutation of Conjecture 1.20)
* Greedy.Jump.densities (lower density 1/2, upper density 8/13)
* Greedy.Jump.nonautomatic (no integer base recognizes the counterexample)
* Greedy.Form.survives_iff (finite survival test)
* Greedy.Form.survives_iff_outside (same test outside slopes 0 and 1)
* Greedy.Form.negative_cofinite (all sufficiently large integers)
* Greedy.density_iff_periodic_zero (zero sum)
* Greedy.Form.checkZero_iff (finite certificate of a periodic run)
* Greedy.Spectral.counterexample_1_19 (first clause of Conjecture 1.19)
* Greedy.Hidden.counterexample_1_19_second (second clause of Conjecture 1.19)
* Greedy.Strip.single_core (Appendix A.2, question 5)
* Greedy.Strip.Final.period (period preserved under window refinement)
* Greedy.Strip.reversal (all words under the union-machine hypothesis)
* Greedy.Trap.conjecture_1_22 (periodic sets with multiple residue classes)
* Greedy.Form.enters_trap_iff (finite decision from the coefficients)
* Greedy.Trap.Witness.check_iff (finite periodicity certificates)
* Greedy.Trap.Census.periods (53 explicit signed forms)
* Greedy.Positive.classification (only (1,1) in the nonnegative class)
* Greedy.Index.question_A_2_9 (nonregular enumeration of an automatic set)
* Greedy.Index.minimal (all 89 states reachable and pairwise distinguishable)
* Greedy.Index.exact_growth (algebraic growth rate, exponent below 5/6)
* Greedy.Index.term_eq (executable one-based selection by rank)

See paper/ for proofs and the correspondence with the source definitions.
-/

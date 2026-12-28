# Greedy sequences avoiding linear expressions

[**Read the 88-page collection**](output/pdf/collection.pdf) · [Mathematical overview](RESULTS.md) · [Lean library](Conjectures.lean) · [Verification report](verification/report.json)

Pick the least integer larger than the last term that keeps the selected terms disjoint from the outputs of a fixed linear expression. When can the resulting sequence have arbitrarily long gaps? When can a finite automaton recognize its terms?

These twelve research manuscripts study the questions in Hoàng Xuân Thanh’s [*Greedy Sequences Avoiding Linear Expressions*, v2.1](https://doi.org/10.5281/zenodo.25410610). Problem numbers and references to open questions refer to that edition. The English texts are AI-assisted translations of the Chinese manuscripts. They have not been peer reviewed. No claim of priority is made.

For a first example, compare [paper 01](output/pdf/signed.pdf) with [paper 04](output/pdf/jumps.pdf). A coefficient sum of at least two forces bounded gaps in every infinite run. At sum one, the vector $(6,-6,6,-8,-10,16,-3)$ produces gaps of length $14\cdot 4^r+1$ for every $r\ge 0$.

## Papers and proofs

The titles link to individual PDFs. The Lean links give starting points for the proofs. The [common definitions](Conjectures/Greedy/Model.lean) use zero-based indices. The main results of paper 03 use one-based indices.

| No. | Paper | Source | Lean |
| --- | --- | --- | --- |
| 01 | [Bounded gaps and automaticity for signed forms](output/pdf/signed.pdf) | [TeX](paper/signed.tex) | [Bound](Conjectures/Greedy/Bounded.lean) · [Automaton](Conjectures/Greedy/Automatic.lean) |
| 02 | [The exact gap word for a dyadic family](output/pdf/dyadic.pdf) | [TeX](paper/dyadic.tex) | [Period](Conjectures/Dyadic/Theorem.lean) |
| 03 | [Sums at equally spaced positions](output/pdf/progressions.pdf) | [TeX](paper/progressions.tex) | [Bounds](Conjectures/Progressions/Theorem.lean) · [Counterexample](Conjectures/Progressions/Counterexample.lean) |
| 04 | [Unbounded gaps with coefficient sum one](output/pdf/jumps.pdf) | [TeX](paper/jumps.tex) | [Gaps](Conjectures/Jump/Theorem.lean) · [Densities](Conjectures/Jump/Density.lean) |
| 05 | [Two sufficient conditions for ultimately periodic gaps](output/pdf/unit.pdf) | [TeX](paper/unit.tex) | [Criteria](Conjectures/Unit/Theorem.lean) |
| 06 | [Backward pairs and a binary triangle](output/pdf/backward.pdf) | [TeX](paper/backward.tex) | [First return](Conjectures/Orbit/Theorem.lean) · [Closed forms](Conjectures/Pascal/Theorem.lean) |
| 07 | [Nonpositive sums and periodicity certificates](output/pdf/nonpositive.pdf) | [TeX](paper/nonpositive.tex) | [Cofiniteness](Conjectures/Nonpositive/Theorem.lean) · [Density](Conjectures/Nonpositive/Density.lean) |
| 08 | [Two counterexamples to a spectral criterion](output/pdf/spectral.pdf) | [TeX](paper/spectral.tex) | [Three states](Conjectures/Spectral/Theorem.lean) · [Fifteen states](Conjectures/Hidden/Theorem.lean) |
| 09 | [Final classes and periods under window enlargement](output/pdf/windows.pdf) | [TeX](paper/windows.tex) | [Lifts](Conjectures/Windows/Lift.lean) · [Reversal](Conjectures/Windows/Reversal.lean) |
| 10 | [Periodic residue classes and finite tests](output/pdf/traps.pdf) | [TeX](paper/traps.tex) | [Equivalence](Conjectures/Traps/Theorem.lean) · [Certificates](Conjectures/Traps/Census.lean) |
| 11 | [Periodic gaps for nonnegative coefficients](output/pdf/positive.pdf) | [TeX](paper/positive.tex) | [Classification](Conjectures/Positive/Theorem.lean) |
| 12 | [A nonregular enumeration and the discrepancy of holes](output/pdf/enumeration.pdf) | [TeX](paper/enumeration.tex) | [Enumeration](Conjectures/Index/Theorem.lean) · [Growth](Conjectures/Index/Rate.lean) |

To search all 170 audited declarations, download and extract the repository, then open [`index.html`](index.html) in a browser. The page includes the types and proof text, three interactive examples and links to the corresponding manuscripts. It works offline.

## Scope of verification

The [audit](verification/audit.txt) lists the axioms used by 170 selected declarations. The check permits only `propext`, `Classical.choice` and `Quot.sound`. Six checkers accepted the exported declarations and their dependencies. The [report](verification/report.json) records the Lean version, Mathlib revision, checks and source hashes. The [worked examples](examples/Pairs.lean) and [boundary cases](examples/Boundaries.lean) compile separately.

The Lean statements specify the exact hypotheses and scope of each proof. In particular,

- Paper 07 leaves open whether every infinite zero-sum run has periodic gaps on a tail. The [7,880 finite cases](checks/zero-cases.csv) were checked by running the Lean verifiers.
- Paper 10 supplies [53 kernel-checked certificates](Conjectures/Traps/Census.lean). The [search](checks/traps.csv) was inconclusive on 46,446 other inputs.
- The [long orbit table](checks/orbits.csv) in paper 06 is numerical evidence. The proof of the Lean algorithm does not certify the C implementations. The collision counts in sections 4 and 10 of paper 12 use a written argument with a [finite check](scripts/check_collisions.py).

## Reproduce the checks

Use Python 3.10 or later, Git and the Lean toolchain pinned in [`lean-toolchain`](lean-toolchain). Run these commands from the repository root. The first fetches the required Mathlib cache and builds the library.

```sh
python scripts/verify.py --cache
lake env lean -DwarningAsError=true examples/Pairs.lean
lake env lean -DwarningAsError=true examples/Boundaries.lean
python scripts/check_collisions.py
python scripts/build_index.py --check
```

The full run also requires Clang or GCC and the six checkers listed in the report in the Lean toolchain’s `bin` directory. It can take several minutes. It writes fresh outputs to `tmp/verification/`, leaving the published [verification files](verification) intact.

```sh
python scripts/verify.py --recheck --kernels --numbers --orbits
```

For a smaller run, `python scripts/verify.py --replay` uses just `leanchecker` for the export. The following commands evaluate selected terms in papers 03 and 12.

```sh
lake env lean --run checks/Eval.lean 2 36 1000000000000000000000000000000
lake env lean --run checks/Select.lean 1000 1330 1331
```

## Rebuild the manuscripts

Use XeLaTeX with STIX Two Text and Math, TeX Gyre Heros, Latin Modern Mono and the packages in [`notes.sty`](paper/notes.sty). The collection builder also needs PyMuPDF (tested with 1.25.2). It draws the cover graph from the greedy rule, builds the contents and verifies the links, bookmarks and page images.

```sh
python scripts/build_papers.py
python scripts/build_collection.py
```

To compare the source against the distributed edition without replacing PDFs, use `python scripts/build_papers.py --compare` with Poppler installed, followed by `python scripts/build_collection.py --check`.

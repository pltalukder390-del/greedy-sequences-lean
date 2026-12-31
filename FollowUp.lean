module

public import FollowUp.MultiplierDensity
public import FollowUp.FirstDifference
public import FollowUp.Suffix
public import FollowUp.Density
public import FollowUp.Window
public import FollowUp.DyadicScaling
public import FollowUp.BinaryMinimal
public import FollowUp.ResidueDensities
public import FollowUp.ScaleTheorem
public import FollowUp.FactorTheorem
public import FollowUp.PolynomialPairs
public import FollowUp.ThirdsChanged
public import FollowUp.ThirdsWords
public import FollowUp.ThirdsCoverage
public import FollowUp.ThirdsScan
public import FollowUp.CenterExclusions
public import FollowUp.BilateralGrid
public import FollowUp.BilateralCensus
public import FollowUp.SuccessiveTheorem
public import FollowUp.WeightedLengths
public import FollowUp.WeightedSparse
public import FollowUp.LengthPrefix
public import FollowUp.ExtremalEven
public import FollowUp.PairMaximum
public import FollowUp.BandTheorem
public import FollowUp.RateTheorem
public import FollowUp.SpliceSparse
public import FollowUp.UpperAsymptotic
public import FollowUp.HarmonicDensity
public import FollowUp.EndpointSharp
public import FollowUp.EndpointFamily
public import FollowUp.EndpointEquality
public import FollowUp.LagDiagonal
public import FollowUp.ShapeSpectrum
public import FollowUp.ShapeSharp
public import FollowUp.EdgeTheorem
public import FollowUp.NineAperiodic
public import FollowUp.WideProgressions
public import FollowUp.WidePeak
public import FollowUp.MixedSharp
public import FollowUp.MixedThreshold
public import FollowUp.OrderResult
public import FollowUp.StrideGate
public import FollowUp.SwitchResult
public import FollowUp.DriftResult
public import FollowUp.PhaseResult
public import FollowUp.RaysResult
public import FollowUp.MirrorResult
public import FollowUp.CoincidenceResult
public import FollowUp.TwelveResult
public import FollowUp.ManyResult
public import FollowUp.SpacingResult
public import FollowUp.SaturationResult
public import FollowUp.DefectExtremal
public import FollowUp.StairResult
public import FollowUp.AscentResult
public import FollowUp.Summit

/-!
# Greedy sequences, second series

Use the version in lean-toolchain and the dependencies in lake-manifest.json.
From the repository root, run

    lake exe cache get
    lake -f Proofs.lean build
    lake -f Proofs.lean env lean -DwarningAsError=true checks/Audit.lean
    lake -f Proofs.lean env lean -DwarningAsError=true checks/FollowUp.lean

The first audit selects 170 declarations in Conjectures. The second selects
2,538 in FollowUp, including lemmas and finite certificates. The only
axioms used are propext, Classical.choice and Quot.sound. To replay the
exports with the six standalone checkers, run

    lake -f Proofs.lean env lean --run checks/Replay.lean A
    lake -f Proofs.lean env lean --run checks/Replay.lean B

See checks/Replay.lean for individual checker names and the export option.
The two finite computations below are separate from those proof exports.

* B13. Regenerate the three finite refutations with the toolchain's CaDiCaL
  and replay them with the Lean predicate in Recipe.sound. Run one test at
  a time by appending low, middle or high to the command.
* B14. Evaluate the two signed integer arrays in checks/Harmonic.lean.
  Its optional end-to-end theorems use one additional assumption about
  native evaluation. The file prints the dependencies of each statement.

    lake -f Proofs.lean env lean --run checks/Upper.lean
    lake -f Proofs.lean env lean -DwarningAsError=true checks/Harmonic.lean

## Reading guide

English papers are in output/pdf/followup and their XeLaTeX sources are
in paper/followup. Each line gives the paper and a Lean entry point.

* B01  decimal.pdf  —  FollowUp/DecimalTheorem.lean
* B02  dilations.pdf  —  FollowUp/Classification.lean
* B03  gaps.pdf  —  FollowUp/GapWitnesses.lean
* B04  dyadic.pdf  —  FollowUp/ResidueDensities.lean
* B05  scales.pdf  —  FollowUp/ScaleTheorem.lean
* B06  thirds.pdf  —  FollowUp/ThirdsScan.lean
* B07  centers.pdf  —  FollowUp/BilateralCensus.lean
* B08  lengths.pdf  —  FollowUp/LengthTheorem.lean
* B09  extremal.pdf  —  FollowUp/PairMaximum.lean
* B10  bands.pdf  —  FollowUp/BandTheorem.lean
* B11  rates.pdf  —  FollowUp/RateTheorem.lean
* B12  splice.pdf  —  FollowUp/SpliceSpectrum.lean
* B13  upper.pdf  —  FollowUp/UpperAsymptotic.lean
* B14  harmonic.pdf  —  FollowUp/EndpointEquality.lean
* B15  lag.pdf  —  FollowUp/ShapeTheorem.lean
* B16  ternary.pdf  —  FollowUp/NineTheorem.lean
* B17  wide.pdf  —  FollowUp/WideTheorem.lean
* B18  mixed.pdf  —  FollowUp/MixedSharp.lean
* B19  ordered.pdf  —  FollowUp/OrderResult.lean
* B20  stride.pdf  —  FollowUp/StrideGate.lean
* B21  switch.pdf  —  FollowUp/SwitchResult.lean
* B22  drift.pdf  —  FollowUp/DriftResult.lean
* B23  phase.pdf  —  FollowUp/PhaseResult.lean
* B24  rays.pdf  —  FollowUp/RaysResult.lean
* B25  mirror.pdf  —  FollowUp/MirrorResult.lean
* B26  coincidence.pdf  —  FollowUp/CoincidenceResult.lean
* B27  twelve.pdf  —  FollowUp/TwelveResult.lean
* B28  many.pdf  —  FollowUp/ManyResult.lean
* B29  spacing.pdf  —  FollowUp/SpacingResult.lean
* B30  saturation.pdf  —  FollowUp/SaturationResult.lean
* B31  defect.pdf  —  FollowUp/DefectResult.lean
* B32  staircase.pdf  —  FollowUp/StairResult.lean
* B33  ascent.pdf  —  FollowUp/AscentResult.lean
* B34  summit.pdf  —  FollowUp/Summit.lean
-/

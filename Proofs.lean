import Lake
open Lake DSL

/- The original project and its pinned dependencies remain usable unchanged.
   From the repository root, run 'lake -f Proofs.lean build' for both series.
   The declarations selected for inspection are listed in checks/Audit.lean
   and checks/FollowUp.lean. See FollowUp.lean for the finite computations. -/

package researchNotes

require "leanprover-community" / "mathlib" @ git "v4.37.1"

@[default_target] lean_lib Conjectures
@[default_target] lean_lib FollowUp where
  leanOptions := #[⟨`warningAsError, true⟩]

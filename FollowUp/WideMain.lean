module

public import FollowUp.WideGap
public import FollowUp.WideData.Graph

/-!
# A binary automaton with sharp gap seventeen
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Binary

theorem witness : (D.label (D.walk 14 13700)).take=true ∧
    (D.label (D.walk 14 13700)).right=17 := by decide +kernel

theorem checked_gap : Sharp (listOf D.stream) :=
  valid.sharp (by decide : 13700<2^14) witness

end Binary

/-- Observation 7.8, second pair. The gap is bounded sharply and the
characteristic word is automatic in base two. -/
theorem binary_pair : Solves ∧ ∀ a, Run plus backward a →
    Automatic 2 (fun n => Occurs a n) ∧ Sharp a := by
  refine ⟨Binary.valid.unique,fun a r => ?_⟩
  rw [r.unique Binary.valid.run]
  exact ⟨Binary.valid.automatic,Binary.checked_gap⟩

end Greedy.DyadicPair

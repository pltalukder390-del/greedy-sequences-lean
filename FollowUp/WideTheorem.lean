module

public import FollowUp.WideMain
public import FollowUp.WideLoops
public import FollowUp.WideData.Reduced

/-!
# The exact size, optimal gap and aperiodicity of the binary pair
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Binary

/-- The two shifts by 632, before and after multiplication by 64. -/
def loop : Loop := ⟨642,632,715,6,27⟩

theorem returns : S.tests store loop := by decide +kernel

theorem least : Lag.Minimal (listOf D.stream) 2 70176 :=
  reduced.minimal valid

end Binary

theorem exact_size : ∀ a, Run plus backward a → Lag.Minimal a 2 70176 := by
  intro a h
  rw [h.unique Binary.valid.run]
  exact Binary.least

theorem nonperiodic : NoPeriod :=
  Binary.reduced.obstruction Binary.valid Binary.loop Binary.returns

/-- The second pair in Observation 7.8. Minimality refers to all finite
binary words read most significant digit first, including leading zeros. -/
theorem resolved : Solves ∧ ∀ a, Run plus backward a →
    Automatic 2 (fun n => Occurs a n) ∧ Sharp a ∧ Lag.Minimal a 2 70176 ∧
    ¬Trap.Eventual (fun n => Occurs a n) ∧ ¬PeriodicGaps a := by
  refine ⟨binary_pair.1,fun a h => ?_⟩
  obtain ⟨u,v⟩ := binary_pair.2 a h
  exact ⟨u,v,exact_size a h,nonperiodic a h⟩

end Greedy.DyadicPair

module

public import FollowUp.WideDensity
public import FollowUp.WideTwins

/-!
# Every eventually periodic word has many disagreements
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Binary

theorem entrance : S.locate store 15 11614=phase 0 ∧
    S.locate store 15 11617=phase 3 ∧ S.locate store 15 16791=phase 6 := by
  decide +kernel

theorem pure {n t : ℕ} (b : n<2^15) (e : S.locate store 15 n=phase t)
    (k i : ℕ) (l : i<2^k) : bits (n*2^k+i)=pattern (t*2^k+i) := by
  rw [reduced.evaluates valid b] at e
  rw [bits,Function.comp_apply,mul_comm n,mul_comm t,
    pathsChecked.repeat_block reduced valid e k l]
  exact (pathsChecked.cycle _).1

theorem phase_zero (k i : ℕ) (l : i<2^k) :
    bits (11614*2^k+i)=pattern i := by
  simpa using pure (by decide) entrance.1 k i l

theorem twins : Twins bits := fun k =>
  ⟨pure (by decide) entrance.2.1 k,pure (by decide) entrance.2.2 k⟩

end Binary

theorem canonical {f : ℕ → Bool} {a : ℕ → ℤ}
    (h : Run plus backward a) (v : Represents f a) : f=Binary.bits := by
  rw [h.unique Binary.valid.run] at v
  funext n
  exact Bool.eq_iff_iff.mpr ((v n).trans (Binary.represents n).symm)

/-- Although all fixed finite tests give the frequencies of a 26-periodic
word, the lower density of disagreements with any eventually periodic
word is at least 1/100000. -/
theorem far_from_periodic {f : ℕ → Bool} {a : ℕ → ℤ}
    (h : Run plus backward a) (v : Represents f a) : Far f := by
  rw [canonical h v]
  exact Binary.twins.far

end Greedy.DyadicPair

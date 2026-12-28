module

public import Conjectures.Hidden.Spectrum
public import Conjectures.Hidden.Minimal

/-!
# Refutation of the second clause of Conjecture 1.19

The base-five minimal automaton has second eigenvalue 3, strictly
between 1 and 5, but the discrepancy is uniformly bounded.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

/-- The least and greatest errors are both witnessed in the first run of ones. -/
theorem sharp {a : ℕ → ℤ} (h : form.Run a) :
    (∀ i : ℕ, 1 ≤ 6*((i:ℤ)+1)-5*a i ∧ 6*((i:ℤ)+1)-5*a i ≤ 19) ∧
    6-5*a 0 = 1 ∧ 6*19-5*a 18 = 19 := by
  have small (i : ℕ) (hi : i < 19) : a i = (i:ℤ)+1 := by
    induction i with
    | zero => exact h.init _ (by decide)
    | succ i ih =>
      have prev := ih (by omega)
      have here : Occurs a (a i+1) := by
        rw [prev,show (i:ℤ)+1+1 = ↑(i+2:ℕ) by omega,← correct h,seed _ (by omega)]
        omega
      rw [(one_step h i).mp here,prev]
      omega
  refine ⟨fun i => ⟨?_,(bounded h i).2⟩,by rw [small 0 (by decide)]; decide,
    by rw [small 18 (by decide)]; decide⟩
  have bit : lit (Q (a i).toNat) = true :=
    (correct h _).mpr ⟨i,(Int.toNat_of_nonneg (h.pos i).le).symm⟩
  have step' := actual_total h i
  rw [step,ite_eq_left bit] at step'
  have := error_bound (a i).toNat
  omega

theorem counterexample_1_19_second :
    form.slope = 5 ∧ (∃ a, form.Run a) ∧ Minimal ∧
    (∀ (K : Type) [Field K] [CharZero K] (z : K),
      Eigen z ↔ z = 5 ∨ z = 3 ∨ z = 1 ∨ z = 0 ∨ z = -1) ∧
    ∀ a, form.Run a →
      (∀ ds, ds ∈ machine.accepts ↔ Occurs a (readDigits ds)) ∧
      (∀ n, -5 ≤ total 0 n ∧ total 0 n ≤ 14) ∧
      ∀ i : ℕ, 1 ≤ 6*((i:ℤ)+1)-5*a i ∧ 6*((i:ℤ)+1)-5*a i ≤ 19 :=
  ⟨slope,⟨_,infinite⟩,minimal,fun _ _ _ => spectrum,
    fun _ h => ⟨recognizes h,error_bound,(sharp h).1⟩⟩

end Greedy.Hidden

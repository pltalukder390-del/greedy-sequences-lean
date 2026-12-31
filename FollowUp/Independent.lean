module

public import FollowUp.Dilations
public import Conjectures.Positive.Theorem

/-!
# Counterexamples to the only-if implication of Conjecture 4.1

The two strictly positive forms (t,t) and (t²,t²) give the same
sequence for every odd t ≥ 3. Its three-state automaton reads base 2t,
although the two coefficient sums cannot be powers of a common integer.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Dilations
open Spectral Several

def CommonBase (x y : ℕ) : Prop :=
  ∃ b i j : ℕ, 2 ≤ b ∧ 0 < i ∧ 0 < j ∧ b^i = x ∧ b^j = y

/-- A number congruent to two modulo four cannot be a proper power. -/
theorem single_exponent {b i t : ℕ} (odd : t % 2 = 1) (hi : 0 < i)
    (eq : b^i = 2*t) : i = 1 := by
  have even : 2 ∣ b := by
    by_contra ne
    have one : b%2 = 1 := by omega
    have oddPow : b^i % 2 = 1 := by rw [Nat.pow_mod,one,one_pow]; decide
    omega
  by_contra ne
  have four : 4 ∣ 2*t := by
    rw [← eq]
    exact dvd_trans (show 4 ∣ b^2 by rw [sq]; exact Nat.mul_dvd_mul even even)
      (pow_dvd_pow b (show 2 ≤ i by omega))
  omega

theorem independent {t : ℕ} (ht : 2 ≤ t) (odd : t%2 = 1) :
    ¬ CommonBase (radix t) (radix (t*t)) := by
  rintro ⟨b,i,j,_,hi,hj,ei,ej⟩
  have oddSq : (t*t)%2 = 1 := by rw [Nat.mul_mod,odd]
  rw [single_exponent odd hi ei,pow_one] at ei
  rw [single_exponent oddSq hj ej,pow_one] at ej
  have big := Nat.mul_le_mul_right t ht
  unfold radix at ei ej
  omega

theorem pair_positive {t : ℕ} (ht : 2 ≤ t) : Positive (pair t ht) :=
  ⟨by exact Nat.zero_lt_one,by change (0:ℤ) < t; omega,
    by change (0:ℤ) < t; omega, fun _ _ => Int.natCast_nonneg _⟩

theorem not_periodic {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}
    (h : (pair t ht).Run a) : ¬ Trap.Eventual (fun n => Occurs a n) := by
  intro per
  have eq := ((pair_positive ht).necessary h ((Trap.periodic_iff_gaps h).mp per)).2.1
  change (t:ℤ) = 1 at eq
  omega

theorem pair_automatic {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}
    (h : (pair t ht).Run a) : Automatic (radix t) (fun n => Occurs a n) :=
  ⟨by have := base_lb ht; omega,Mark,inferInstance,machine t,recognizes h⟩

theorem subcritical {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    x+y < x*y := by
  have hh := Nat.mul_le_mul_right y hx
  have hk := Nat.mul_le_mul_left x hy
  omega

theorem square_lb {t : ℕ} (ht : 2 ≤ t) : 2 ≤ t*t := by
  have := Nat.mul_le_mul ht ht
  omega

/-- The inequality x+y < x*y is the cleared-denominator version of
1/x + 1/y < 1, where x,y are the positive sums. -/
theorem independent_family {t : ℕ} (ht : 2 ≤ t) (odd : t%2 = 1) :
    let F := pair t ht
    let G := pair (t*t) (square_lb ht)
    Positive F ∧ Positive G ∧ F ≠ G ∧
    F.slope = radix t ∧ G.slope = radix (t*t) ∧
    radix t + radix (t*t) < radix t * radix (t*t) ∧
    ¬ CommonBase (radix t) (radix (t*t)) ∧ Minimal t ∧
    ∃ a, Several.Run F G a ∧ (∀ b, Several.Run F G b → b = a) ∧
      F.Run a ∧ ¬ Trap.Eventual (fun n => Occurs a n) ∧
      Automatic (radix t) (fun n => Occurs a n) := by
  dsimp only
  have h := exists_run ht
  have common : ¬ t.Coprime t := by rw [Nat.coprime_self]; omega
  have r := (joint_iff h (square_lb ht)).mpr (odd_common h odd common)
  refine ⟨pair_positive ht,pair_positive (square_lb ht),?_,slope ht,slope (square_lb ht),
    subcritical (base_lb ht) (base_lb (square_lb ht)),independent ht odd,minimal ht,
    _,r,fun _ hr => hr.unique r,h,not_periodic h,pair_automatic h⟩
  intro eq
  have last := congrArg Form.last eq
  change (t:ℤ) = ↑(t*t) at last
  have := Nat.mul_le_mul_right t ht
  omega

/-- The explicit instance, with every side condition expressed for the two
actual rules. -/
theorem conjecture_4_1_false :
    let F := pair 3 (by decide)
    let G := pair 9 (by decide)
    Positive F ∧ Positive G ∧ F ≠ G ∧
    F.slope = 6 ∧ G.slope = 18 ∧
    (6:ℕ) + 18 < 6 * 18 ∧ ¬ CommonBase 6 18 ∧ Minimal 3 ∧
    ∃ a, Several.Run F G a ∧ (∀ b, Several.Run F G b → b = a) ∧
      F.Run a ∧ ¬ Trap.Eventual (fun n => Occurs a n) ∧
      Automatic 6 (fun n => Occurs a n) :=
  independent_family (t := 3) (by decide) (by decide)

end Greedy.Dilations

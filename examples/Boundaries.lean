import Conjectures.Greedy.Survival
import Conjectures.Traps.Balance

/-!
Boundary checks for two hypotheses in papers 01 and 10. This example uses
the existing library and is separate from its list of audited declarations.
The examples test assertions after a hypothesis is dropped.
-/

set_option autoImplicit false
open Greedy Finset

namespace ProofReview

/- Paper 01. Let c = (1, -2, 1, 1), so S = 1. On consecutive integers
the second difference of the first three entries is zero. Every trial
fails (R2). The process stops at once while the auxiliary sequence keeps
taking unit steps.
-/
def unitForm : Form :=
  ⟨3, fun i => if i = 1 then -2 else 1, 1, by decide⟩

def consecutive (i : ℕ) : ℤ := (i : ℤ) + 1

theorem always_fixed (k : ℕ) (x : ℤ) :
    unitForm.trial consecutive k x = x := by
  simp [Form.trial, unitForm, Finset.sum_range_succ, consecutive]
  ring

theorem no_legal (k : ℕ) (x : ℤ) : ¬ unitForm.Legal consecutive k x :=
  fun ok => ok.2.1 (always_fixed k x)

-- This is exactly the auxiliary sequence defined by the library.
theorem fallback_eq : unitForm.compute = consecutive := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases early : n < unitForm.d
    · exact unitForm.compute_path.init n early
    have empty : ¬ (unitForm.trials (unitForm.history n) (n-unitForm.d)
        (Form.previous (unitForm.history n) n)).Nonempty := by
      rintro ⟨x,hx⟩
      have ok := (mem_filter.mp hx).2
      apply no_legal (n-unitForm.d) x
      exact ok.transfer (fun i hi =>
        (unitForm.history_eq (n := n) (by omega)).trans (ih i (by omega)))
    rw [Form.compute, Form.step, ite_eq_right early, Form.select, dite_eq_right empty,
      unitForm.previous_eq]
    have hn : 0 < n := by change ¬ n < 3 at early; omega
    rw [Form.previous, ite_eq_right hn.ne', ih _ (by omega)]
    unfold consecutive
    omega

theorem auxiliary : unitForm.Path consecutive :=
  fallback_eq ▸ unitForm.compute_path

-- If the left endpoint p is arbitrary as in free_point, removing the slope
-- assumption allows old outputs to cover an interval longer than W(1). Use p = 3.
theorem blocked_interval :
    unitForm.cutoff 1 = 8248 ∧
    ∀ x : ℤ, 3 < x → x ≤ 3 + 8249 →
      ∃ i < 8249, unitForm.value consecutive i = x := by
  refine ⟨by decide +kernel, ?_⟩
  intro x lo hi
  refine ⟨(x-4).toNat, by omega, ?_⟩
  rw [Form.value, always_fixed]
  change (((x-4).toNat + 3 : ℕ) : ℤ) + 1 = x
  omega

-- In Lemma 6 take B = 1, L = 8249, k = 148482 and i = k + d - 1.
-- All gaps equal 1. Both gap conditions and the height condition hold.
theorem height_alone_is_insufficient :
    unitForm.Path consecutive ∧ unitForm.slope = 1 ∧
    unitForm.cutoff 1 < 8249 ∧
    (∀ j, consecutive (j+1) - consecutive j = 1) ∧
    (unitForm.cost + 1) * ((unitForm.d : ℤ) * 8249) < consecutive 148482 ∧
    ¬ ∃ x, unitForm.Legal consecutive 148482 x := by
  refine ⟨auxiliary, by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_⟩
  · intro j
    simp [consecutive]
  · exact fun ⟨x, ok⟩ => no_legal 148482 x ok

/- Paper 10. The true greedy sequence for c = (2) starts with 1, 3.
Trial 2 fails (R1) and has nonzero error. This example tests only the trial
estimate. The final result separately considers the periodic tail hypothesis.
-/
def twice : Form := ⟨0, fun _ => 0, 2, by decide⟩

theorem zero_degree_trial :
    twice.Run twice.compute ∧
    (∃ G : ℤ, 0 < G ∧ ∀ i, twice.compute (i+1) - twice.compute i ≤ G) ∧
    twice.compute 0 = 1 ∧ twice.compute 1 = 3 ∧
    twice.value twice.compute 0 = 2 ∧ twice.trial twice.compute 1 2 = 4 ∧
    ∀ G : ℤ, twice.cost * ((twice.d : ℤ) * G) <
      |twice.trial twice.compute 1 2 - twice.slope * twice.compute 1| := by
  have run := Form.survives_of_last twice (by decide)
  have h : twice.compute 1 = 3 := by decide +kernel
  refine ⟨run, Form.bounded_gaps run (by decide +kernel), by decide +kernel,
    h, by decide +kernel, by decide +kernel, ?_⟩
  intro G
  rw [h]
  norm_num [twice, Form.cost, Form.slope, Form.trial]

-- Compute directly when d = 0 and use the window span when d > 0.
theorem split_trial_bound {F : Form} {a : ℕ → ℤ} {G : ℤ}
    (inc : StrictMono a) (gaps : ∀ j, a (j+1) - a j ≤ G)
    (k : ℕ) (x : ℤ) (lo : a (k+F.d-1) < x) (hi : x ≤ a (k+F.d)) :
    (F.d = 0 ∧ F.trial a k x = F.slope * x) ∨
    (0 < F.d ∧ |F.trial a k x - F.slope * a k| ≤ F.cost * ((F.d : ℤ) * G)) := by
  by_cases hd : F.d = 0
  · exact Or.inl ⟨hd, by simp [Form.trial, Form.slope, hd]⟩
  have prev : ∀ i < F.d, a (k+i) ≤ x :=
    fun i hi' => (inc.monotone (by omega : k+i ≤ k+F.d-1)).trans lo.le
  have low : a k ≤ x := by simpa using prev 0 (by omega)
  have span := Form.rise (p := a) (x := k) (B := G) F.d (fun j _ _ => gaps j)
  exact Or.inr ⟨by omega, (Form.trial_error inc k x low prev).trans
    (mul_le_mul_of_nonneg_left (by omega) F.cost_nonneg)⟩

-- The converse in Theorem 3 also assumes an actual periodic tail. For d = 0
-- the selected classes modulo q and output classes modulo Sq agree at residue
-- zero. This contradicts the complement relation of Theorem 1 in paper 10.
theorem no_periodic_singleton {F : Form} {a : ℕ → ℤ}
    (h : F.Run a) (hs : 2 ≤ F.slope) (hd : F.d = 0) :
    ¬ PeriodicGaps a := by
  intro per
  obtain ⟨j,b,q,hb,hq,shift⟩ := Trap.shift_of_gaps h.inc per
  have complement := Trap.balance_of_shift h hs hb hq shift 0
  have value (i : ℕ) : F.value a i = F.slope * a i := by
    simp [Form.value, Form.trial, Form.slope, hd]
  have same : Trap.Residues a j b q 0 ↔
      Trap.Residues (F.value a) j b (F.slope*q) 0 := by
    constructor
    · rintro ⟨r,hr,he⟩
      refine ⟨r,hr,?_⟩
      rw [Int.zero_emod] at he
      rw [Int.zero_emod, value, eq_comm, ← Int.dvd_iff_emod_eq_zero]
      exact mul_dvd_mul_left _ (Int.dvd_iff_emod_eq_zero.mpr he.symm)
    · rintro ⟨r,hr,he⟩
      refine ⟨r,hr,?_⟩
      rw [Int.zero_emod, value] at he
      obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr he.symm
      rw [mul_assoc] at hk
      rw [Int.zero_emod, eq_comm, ← Int.dvd_iff_emod_eq_zero]
      exact ⟨k, mul_left_cancel₀ (by omega : F.slope ≠ 0) hk⟩
  have no : ¬ Trap.Residues a j b q 0 := fun x => complement.mp x (same.mp x)
  exact no (complement.mpr (fun y => no (same.mpr y)))

#print axioms fallback_eq
#print axioms blocked_interval
#print axioms height_alone_is_insufficient
#print axioms zero_degree_trial
#print axioms split_trial_bound
#print axioms no_periodic_singleton

end ProofReview

module

public import FollowUp.UniformBlocks
public import FollowUp.BinaryWeights
public import FollowUp.Density

/-!
# Natural densities on every odd-step progression

The threshold in the uniform statement depends on the tolerance
only. Neither the step nor the starting point is fixed in advance.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Binary
open Several ShortGaps

noncomputable def samples (a : ℕ → ℤ) (d b n : ℕ) : ℤ := by
  classical
  exact ∑ j ∈ range n, if Occurs a ↑(d*j+b) then (1:ℤ) else 0

def Uniform (a : ℕ → ℤ) (p q : ℕ) :=
  0 < q ∧ ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ d, Nat.Coprime 2 d → ∀ b,
    (K:ℤ)*|(q:ℤ)*samples a d b n - p*n| ≤ n

variable {Q : Type} {a : ℕ → ℤ} {p q : ℕ}

theorem sample_error (M : Machine Q) (ok : ∀ i : ℕ, Occurs a i ↔ M.word i = true)
    (p q : ℤ) (d b n : ℕ) :
    (∑ i ∈ range n, M.errorAt p q d b i) = q*samples a d b n - p*n := by
  classical
  unfold Machine.errorAt samples
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_comm (n:ℤ)]
  have e (i : ℕ) : M.mark (M.atNum (d*i+b)) =
      if Occurs a ↑(d*i+b) then (1:ℤ) else 0 := by
    unfold Machine.mark
    simp only [ok,Machine.word]
  simp only [e]

theorem of_machine [Fintype Q] [DecidableEq Q] (M : Machine Q) (w : Q → ℤ) {s f : ℕ}
    (pos : 0 < q) (fp : 0 < f)
    (bal : M.Balanced w ((f:ℤ)*p) ((f:ℤ)*q)) (sync : M.Reset s)
    (ok : ∀ i : ℕ, Occurs a i ↔ M.word i = true) : Uniform a p q := by
  refine ⟨pos,?_⟩
  intro K _
  obtain ⟨N,u⟩ := bal.length_bound sync K
  refine ⟨N,?_⟩
  intro n lo d odd b
  have h := u n lo d odd b
  rw [sample_error M ok,mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg
    (Int.natCast_nonneg f),mul_left_comm] at h
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℤ) ≤ f by omega)).trans h

theorem samples_count {F G : Form} (h : Run F G a) (n : ℕ) :
    samples a 1 1 n = countTerms a n := by
  classical
  induction n with
  | zero => simp [samples,countTerms]
  | succ n ih =>
    obtain ⟨j,lo,hi⟩ := h.bracket (x := ↑(n+1)) (by omega)
    have upper := h.count_gap lo hi
    have step : samples a 1 1 (n+1) = samples a 1 1 n +
        if Occurs a ↑(n+1) then 1 else 0 := by
      unfold samples; rw [sum_range_succ,one_mul]
    rw [step,ih,upper]
    rcases eq_or_lt_of_le lo with eq|lt
    · rw [ite_eq_left (show Occurs a ↑(n+1) from ⟨j,eq⟩)]
      cases j with
      | zero => rw [h.first] at eq; rw [show n=0 by omega]; simp [countTerms]
      | succ i =>
        have l := h.inc (show i < i+1 by omega)
        rw [h.count_gap (i := i) (by omega) (by omega)]
        omega
    rw [ite_eq_right (h.between lt hi),h.count_gap (i := j) (by omega) (by omega),add_zero]

theorem Uniform.density {F G : Form} (u : Uniform a p q) (h : Run F G a) :
    HasDensity a p q := by
  refine ⟨u.1,?_⟩
  intro K kp
  obtain ⟨N,c⟩ := u.2 K kp
  refine ⟨N,fun n lo => ?_⟩
  have e := c n lo 1 (by decide) 1
  rwa [samples_count h] at e

theorem ST.uniform (h : Process a) : Uniform a 161 281 :=
  of_machine (f := 2) ST.machine ST.weights (by decide) (by decide)
    ST.stationary ST.synchronizing (ST.correct h)

theorem TU.uniform (h : Run T U a) : Uniform a 8 11 :=
  of_machine (f := 3770496) TU.machine TU.weights (by decide) (by decide)
    TU.stationary TU.synchronizing (TU.correct h)

theorem ST.density (h : Process a) : HasDensity a 161 281 :=
  (ST.uniform h).density h

theorem TU.density (h : Run T U a) : HasDensity a 8 11 :=
  (TU.uniform h).density h

end Greedy.Binary

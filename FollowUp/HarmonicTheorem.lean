module

public import FollowUp.HarmonicPrefix
public import FollowUp.HarmonicInterval

/-!
# A uniform harmonic bound for every admissible infinite sequence
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section

def realPrefix (f : ℕ → ℤ) (N : ℕ) : ℝ := zsum f N

theorem signed_slow {f : ℕ → ℤ} {B : ℤ} (pos : 0 ≤ B) (bound : ∀ i, |f i| ≤ B) :
    Slow (realPrefix f) B where
  pos := by exact_mod_cast pos
  bound := by
    intro n
    have g : |zsum f n| ≤ (n:ℤ) * B := by
      calc
        _ ≤ ∑ i ∈ Ioc 0 n, |f i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Ioc 0 n, B := sum_le_sum (fun i _ => bound i)
        _ = (n:ℤ)*B := by simp [Nat.card_Ioc]
    unfold realPrefix
    exact_mod_cast g
  descent := by
    intro m n le
    have h : ∑ i ∈ Ioc m n, f i ≥ -((n:ℤ) - m)*B := by
      calc
        _ ≥ ∑ _i ∈ Ioc m n, -B := sum_le_sum (fun i _ => (abs_le.mp (bound i)).1)
        _ = -((n:ℤ)-m)*B := by simp [Nat.card_Ioc,Nat.cast_sub le]; ring
    have z : zsum f m + ∑ i ∈ Ioc m n, f i = zsum f n :=
      sum_Ioc_consecutive f (Nat.zero_le _) le
    have u : zsum f m ≤ zsum f n + ((n:ℤ)-m)*B := by linarith only [h,z]
    unfold realPrefix
    exact_mod_cast u

def indicator (a : Stream) (n : ℕ) : ℝ := hit a n

theorem indicator_range (a : Stream) (n : ℕ) :
    0 ≤ indicator a n ∧ indicator a n ≤ 1 := by
  unfold indicator hit
  split <;> simp

theorem indicator_sum (a : Stream) (n : ℕ) :
    accum (indicator a) n = (zsum (hit a) n : ℝ) := by
  simp only [accum,indicator,zsum,Int.cast_sum]

variable {d : Sheet} {b : Margin} {a : Stream}

theorem loss_nonneg (ok : Sound d b) : 0 ≤ d.loss b := by
  unfold Sheet.loss
  have := ok.shiftBound
  have := ok.phiBound
  have := ok.feeBound
  positivity

theorem corrected (ok : Sound d b) (hf : a.Free) :
    Envelope (indicator a) (realPrefix (d.g a)) (realPrefix (d.h a))
      d.D ((d.cap 2+d.cap 3 : ℤ):ℝ) (d.loss b) ((b.B+b.C:ℤ):ℝ) b.B := by
  refine ⟨?_,?_,?_,signed_slow (add_nonneg ok.phiBound ok.feeBound) (g_cost ok hf),
    signed_slow ok.phiBound (incoming_bound ok hf (by decide : 3=2 ∨ 3=3)),?_⟩
  · exact_mod_cast ok.scale
  · exact_mod_cast ok.slope
  · exact_mod_cast loss_nonneg ok
  · intro n
    rw [indicator_sum]
    unfold realPrefix
    exact_mod_cast prefix_bound ok hf n

def mass (a : Stream) (X N : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ (Icc X N).filter a.has, (i:ℝ)⁻¹

theorem mass_eq (a : Stream) (X N : ℕ) :
    mass a X N = ∑ i ∈ Icc X N, indicator a i / i := by
  rw [mass,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : a.has i <;> simp [indicator,hit,e,one_div]

def Sheet.intercept (d : Sheet) (b : Margin) : ℤ :=
  d.D + 4*b.L + 34*b.B + (d.w+10)*b.C

theorem harmonic_bound (ok : Sound d b) (hf : a.Free) {X N : ℕ}
    (px : 0 < X) (le : X ≤ N) :
    d.D * mass a X N ≤ (↑(d.cap 2 + d.cap 3 : ℤ):ℝ) * Real.log ((N:ℝ)/X)
      + d.intercept b := by
  rw [mass_eq]
  apply (interval (corrected ok hf) (indicator_range a) px le).trans
  unfold Sheet.intercept Sheet.loss
  push_cast
  linarith

end

end Greedy.Harmonic

module

public import FollowUp.UpperSix
public import FollowUp.UpperRead
public import Mathlib.Data.Nat.Log

/-!
# Iteration and the finite upper bound
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

variable {A : Finset ℕ}

theorem potential_zero (A : Finset ℕ) {N d : ℕ} (h : N < d) : potential A N d = 0 := by
  have u : 512*N < 576*d := by omega
  have v : 432*N < 576*d := by omega
  unfold potential mass wide stripe cut atCut
  rw [Nat.div_eq_of_lt h,Nat.div_eq_of_lt u,Nat.div_eq_of_lt v]
  simp

theorem iterate (cert : Tests) (good : Free A) (N r d : ℕ)
    (hd : 0 < d) (stop : N < d * 4096^r) :
    2430*d*potential A N d ≤ 1589*N + 486*974*d*r := by
  induction r generalizing d with
  | zero =>
    rw [pow_zero,Nat.mul_one] at stop
    rw [potential_zero _ stop,Nat.mul_zero]
    omega
  | succ r ih =>
    rw [pow_succ',← Nat.mul_assoc] at stop
    have h := ih (d*4096) (by omega) stop
    have step := six_step cert good N d hd
    linarith only [step,h]

theorem mass_all {N : ℕ} (sub : A ⊆ Icc 1 N) : mass A (N+1) = A.card := by
  have e : (range (N+1)).filter (· ∈ A) = A := by
    ext z
    rw [mem_filter,mem_range]
    exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (mem_Icc.mp (sub h)).2,h⟩⟩
  rw [mass,e]

theorem finite_by_depth (cert : Tests) {N r : ℕ} (sub : A ⊆ Icc 1 N)
    (good : Free A) (stop : N+1 < 4096^r) :
    2430*A.card ≤ 1589*(N+1) + 473364*r := by
  have h := iterate cert good (N+1) r 1 (by decide) (by simpa)
  rw [potential,Nat.div_one,mass_all sub] at h
  omega

theorem finite (cert : Tests) {N : ℕ} (sub : A ⊆ Icc 1 N) (good : Free A) :
    2430*A.card ≤ 1589*(N+1) + 473364*(Nat.log 4096 (N+1)+1) :=
  finite_by_depth cert sub good (Nat.lt_pow_succ_log_self (by decide) _)

/-- Raw inputs are only used through the acceptance tests. -/
structure Input where
  rules : ByteArray
  proof : ByteArray

def Input.passes (data : Input) (c : Test) := Binary.accepts c data.rules data.proof

structure Evidence where
  mid : Input
  lo : Input
  hi : Input

def Evidence.passes (e : Evidence) :=
  e.mid.passes central && e.lo.passes lower && e.hi.passes higher

theorem Evidence.tests {e : Evidence} (h : e.passes) : Tests := by
  rw [passes,Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨Binary.sound h.1.1,Binary.sound h.1.2,Binary.sound h.2⟩

theorem verified_upper {e : Evidence} (ok : e.passes) {N : ℕ} (sub : A ⊆ Icc 1 N)
    (good : ConsecutiveSumFree A) :
    2430*A.card ≤ 1589*(N+1) + 473364*(Nat.log 4096 (N+1)+1) :=
  finite (Evidence.tests ok) sub (of_all good)

end Greedy.Upper

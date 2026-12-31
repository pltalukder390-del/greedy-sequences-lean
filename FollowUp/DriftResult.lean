module

public import FollowUp.DriftBound
public import FollowUp.DriftPeak
public import FollowUp.DriftClass

/-!
# Density, sharp discrepancy and nonautomaticity in every base
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ}
variable (r : Run (P L h) Q a)
include r

theorem density : HasDensity a (40*L) (100*L-15) := by
  refine ⟨by omega,?_⟩
  intro K hk
  obtain ⟨B,_,u⟩ := (law r).sublinear (3*K) (by omega)
  refine ⟨(B+1+3*K*(40*L:ℤ)).toNat,?_⟩
  intro x hx
  have lo : B+1+3*K*(40*L:ℤ)≤x := by omega
  have v := u (x+1)
  rw [disc,below,Nat.cast_succ,add_sub_cancel_right] at v
  rw [Nat.cast_sub (show 15≤100*L by omega)]
  push_cast
  have t := abs_sub_le ((100*(L:ℤ)-15)*countTerms a x)
    (40*(L:ℤ)*((x:ℤ)+1)) (40*(L:ℤ)*x)
  rw [show 40*(L:ℤ)*((x:ℤ)+1)-40*L*x=40*L by ring,
    abs_of_nonneg (show (0:ℤ)≤40*L by omega)] at t
  have w := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg K)
  linarith only [v,w,lo,Int.natCast_nonneg x]

theorem sharp_order :
    ∃ N : ℕ, 0<N ∧ ∃ B : ℤ, 0<B ∧ ∀ m : ℕ,
      (3:ℤ)^m≤2^m*|disc L a ((10*L)^m*N)| ∧
      ∀ n : ℕ, n≤(10*L)^m*N → (2:ℤ)^m*|disc L a n|≤3^m*B :=
  (law r).peaks (large_disc r)

omit r in
theorem every_base (h : 5≤L) :
    (∃! a, Run (P L h) Q a) ∧
    ∀ a, Run (P L h) Q a →
      (∀ i, a (i+1)-a i≤5) ∧ (∃ i, a (i+1)-a i=5) ∧
      HasDensity a (40*L) (100*L-15) ∧
      Unbounded (disc L a) ∧
      ∀ r : ℕ, ¬Automatic r (fun n => Occurs a (n:ℤ)) :=
  ⟨exists_unique h,fun _ v => ⟨gaps v,(sharp_gap v).2,density v,large_disc v,no_base v⟩⟩

end Greedy.Switch

module

public import FollowUp.HarmonicBoundary

/-!
# The signed prefix estimate supplied by the local certificate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section

def hit (a : Stream) (n : ℕ) : ℤ := by
  classical
  exact if a.has n then 1 else 0

def Sheet.g (d : Sheet) (a : Stream) (n : ℕ) : ℤ :=
  d.incoming a 2 n + d.room a n

def Sheet.h (d : Sheet) (a : Stream) (n : ℕ) : ℤ := d.incoming a 3 n

def Sheet.s (d : Sheet) (a : Stream) (n : ℕ) : ℤ :=
  d.view a 2 n + d.view a 3 n

def Sheet.loss (d : Sheet) (b : Margin) : ℤ :=
  4*b.L + 3*b.B + d.w*b.C

variable {d : Sheet} {b : Margin} {a : Stream}

theorem local_combined (ok : Sound d b) (hf : a.Free) (n : ℕ) :
    d.D*hit a n + (d.s a n - d.s a (n+1)) + 2*d.g a n + 3*d.h a n -
      d.outgoing a 2 n - d.outgoing a 3 n - d.demand a n ≤ d.cap 2 + d.cap 3 := by
  have p : d.point a 2 n ≤ d.cap 2 := (actual ok hf (by decide : 2=2 ∨ 2=3) n).2.2.2
  have q : d.point a 3 n ≤ d.cap 3 := (actual ok hf (by decide : 3=2 ∨ 3=3) n).2.2.2
  apply le_trans _ (add_le_add p q)
  unfold Sheet.point Sheet.score
  rw [d.view_next,d.view_next]
  have same : d.D*hit a n = if 0 ∈ clip a n d.w then d.D else 0 := by
    by_cases h : a.has n
    · rw [ite_eq_left ((zero_clip ok.width).mpr h)]
      simp [hit,h]
    · rw [ite_eq_right (fun c => h ((zero_clip ok.width).mp c))]
      simp [hit,h]
  rw [same]
  simp only [Sheet.g,Sheet.h,Sheet.s,Sheet.view,Sheet.incoming,Sheet.outgoing,
    Sheet.room,Sheet.demand,Sheet.transfer,
    ite_true,show (3:ℕ) ≠ 2 by decide,ite_false,Nat.cast_ofNat]
  omega

theorem local_total (ok : Sound d b) (hf : a.Free) (N : ℕ) :
    d.D*zsum (hit a) N + (d.s a 1 - d.s a (N+1)) +
      2*zsum (d.g a) N + 3*zsum (d.h a) N -
      zsum (d.outgoing a 2) N - zsum (d.outgoing a 3) N - zsum (d.demand a) N ≤
        (d.cap 2 + d.cap 3) * N := by
  have h := sum_le_sum (s := Ioc 0 N) (fun n _ => local_combined ok hf n)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  rw [show ∑ n ∈ Ioc 0 N, (d.s a n - d.s a (n+1)) =
      d.s a 1 - d.s a (N+1) from zsum_move _ _,sum_const,Nat.card_Ioc,
    Nat.sub_zero,nsmul_eq_mul,mul_comm (N:ℤ)] at h
  exact h

theorem view_cost (ok : Sound d b) (hf : a.Free) (n : ℕ) :
    |d.s a n| ≤ 2*b.L := by
  have p : |d.view a 2 n| ≤ b.L := (actual ok hf (by decide : 2=2 ∨ 2=3) n).1
  have q : |d.view a 3 n| ≤ b.L := (actual ok hf (by decide : 3=2 ∨ 3=3) n).1
  rw [Sheet.s,two_mul]
  exact (abs_add_le _ _).trans (add_le_add p q)

theorem g_cost (ok : Sound d b) (hf : a.Free) (n : ℕ) :
    |d.g a n| ≤ b.B + b.C := by
  have l : 0 ≤ d.room a n :=
    sum_nonneg fun j hj => fee_nonneg ok hf n j (mem_range.mp hj)
  have u := incoming_bound ok hf (by decide : 2=2 ∨ 2=3) n
  unfold Sheet.g
  refine (abs_add_le _ _).trans (add_le_add u ?_)
  rw [abs_of_nonneg l]
  exact room_upper ok hf n

theorem prefix_bound (ok : Sound d b) (hf : a.Free) (N : ℕ) :
    d.D*zsum (hit a) N ≤ (d.cap 2+d.cap 3)*N +
      (zsum (d.g a) (2*N) - 2*zsum (d.g a) N) +
      (zsum (d.h a) (3*N) - 3*zsum (d.h a) N) + d.loss b := by
  have tx := transmit_sum ok hf (by decide : 2=2 ∨ 2=3) N
  have ty := transmit_sum ok hf (by decide : 3=2 ∨ 3=3) N
  have h := charge_bound ok hf N
  have l := (abs_le.mp (view_cost ok hf 1)).1
  have r := (abs_le.mp (view_cost ok hf (N+1))).2
  have e : zsum (d.g a) (2*N) =
      zsum (d.incoming a 2) (2*N) + zsum (d.room a) (2*N) := zsum_add _ _ _
  have t : zsum (d.h a) (3*N) = zsum (d.incoming a 3) (3*N) := rfl
  rw [e,t,Sheet.loss]
  have z := local_total ok hf N
  simp only [show (2:ℕ)-1=1 by rfl,show (3:ℕ)-1=2 by rfl,
    Nat.cast_one,Nat.cast_ofNat,one_mul] at tx ty
  omega

end

end Greedy.Harmonic

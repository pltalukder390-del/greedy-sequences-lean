module

public import FollowUp.EndpointTransfer

/-!
# A prefix inequality based at the left end of a moving interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

noncomputable section

variable {a : Stream} {d : Sheet} {b : Margin} {x n : ℕ}

theorem seg_move (f : ℕ → ℤ) (le : x ≤ n) :
    segment (fun i => f i - f (i+1)) x n = f (x+1)-f (n+1) := by
  rw [segment_diff _ le,zsum_move,zsum_move]
  ring

theorem seg_total (ok : Sound d b) (hf : a.Free) (le : x ≤ n) :
    d.D*segment (hit a) x n + (d.s a (x+1) - d.s a (n+1)) +
      2*segment (d.g a) x n + 3*segment (d.h a) x n -
      segment (d.outgoing a 2) x n - segment (d.outgoing a 3) x n - segment (d.demand a) x n ≤
        ((n:ℤ)-x)*(d.cap 2 + d.cap 3) := by
  have h := sum_le_sum (s := Ioc x n) (fun i _ => local_combined ok hf i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  rw [show ∑ i ∈ Ioc x n, (d.s a i - d.s a (i+1)) =
      d.s a (x+1) - d.s a (n+1) from seg_move _ le,
      sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub le] at h
  exact h

def error (d : Sheet) (b : Margin) : ℤ := 4*b.L + 6*b.B + d.w*b.C

def raised (d : Sheet) (a : Stream) (j : ℕ) : ℤ := d.h a j + 80000000

theorem seg_estimate (ok : Sound d b) (hf : a.Free) (le : x ≤ n) :
    d.D*segment (hit a) x n ≤ ((n:ℤ)-x)*(d.cap 2 + d.cap 3) + error d b +
      (segment (d.g a) (2*x) (2*n)-2*segment (d.g a) x n) +
      (segment (raised d a) (3*x) (3*n)-3*segment (raised d a) x n) := by
  have p := transport ok hf (by decide : 2=2 ∨ 2=3) le
  have q := transport ok hf (by decide : 3=2 ∨ 3=3) le
  have f := charge_segment ok hf le
  have l := (abs_le.mp (view_cost ok hf (x+1))).1
  have r := (abs_le.mp (view_cost ok hf (n+1))).2
  have g : segment (d.g a) (2*x) (2*n) =
      segment (d.incoming a 2) (2*x) (2*n) + segment (d.room a) (2*x) (2*n) :=
    seg_plus _ _ _ _
  have h : segment (d.h a) (3*x) (3*n) = segment (d.incoming a 3) (3*x) (3*n) := rfl
  have u := seg_total ok hf le
  unfold raised error
  rw [g,seg_plus,seg_plus,h,seg_const (Nat.mul_le_mul_left 3 le),seg_const le]
  push_cast
  norm_num only [Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,show (3:ℕ)-1=2 by rfl,
    Nat.cast_one] at p q
  linarith only [p,q,f,l,r,u]

end

end Greedy.Harmonic.EndPoint

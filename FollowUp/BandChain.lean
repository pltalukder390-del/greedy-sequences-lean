module

public import FollowUp.BandBoundary

/-!
# Telescoping the shared endpoint losses

We keep the actual number of candidates separate from proofs of
disjointness. This allows the arithmetic of the endpoints to be
verified independently of the later deletion argument.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def rowCount (s : Band) (N : ℕ) : ℕ :=
  tally s (threshold s.hi N) - tally s (threshold s.lo N)

def mass (s : Band) : ℕ := rate s * (s.hi-s.lo)

def totalMass : List Band → ℕ
  | [] => 0
  | s::t => mass s + totalMass t

def totalCount (N : ℕ) : List Band → ℕ
  | [] => 0
  | s::t => rowCount s N + totalCount N t

def Chain (a : Band) (T : List Band) (cost : ℕ) : Prop :=
  ∀ N, ideal a a.hi N + totalMass T * N ≤
    actual a a.hi N + scale*(cost + denom*totalCount N T)

theorem chain_end {a : Band} {u : ℕ} (h : Between a emptyRow u) : Chain a [] u := by
  intro N
  simpa [totalCount,totalMass] using h N

theorem chain_step {a d : Band} {T : List Band} {u v : ℕ}
    (h : Between a d u) (hd : d.lo ≤ d.hi) (tail : Chain d T v) :
    Chain a (d::T) (u+v) := by
  intro N
  have c := h N
  have t := tail N
  have dm : ideal d d.lo N + mass d*N = ideal d d.hi N := by
    unfold ideal mass
    rw [← Nat.mul_assoc,← Nat.add_mul,← Nat.mul_add,Nat.add_sub_of_le hd,Nat.mul_assoc]
  have da : actual d d.hi N ≤ actual d d.lo N + scale*(denom*rowCount d N) := by
    unfold actual rowCount
    rw [← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  rw [totalMass,totalCount,Nat.add_mul,Nat.mul_add denom]
  rw [Nat.mul_add scale] at t
  rw [Nat.mul_add scale,Nat.mul_add scale,Nat.mul_add scale]
  omega

theorem Chain.lower {T : List Band} {cost : ℕ} (h : Chain emptyRow T cost) (N : ℕ) :
    totalMass T * N ≤ scale*(cost + denom*totalCount N T) := by
  simpa using h N

end Greedy.Bands

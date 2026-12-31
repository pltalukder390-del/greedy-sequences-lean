module

public import FollowUp.DriftDense

/-!
# Aligning four endpoints using a single ratio of powers
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {r s : ℕ} {k x y : ℕ}

def Near (N u z K : ℕ) : Prop := N*u≤z ∧ z≤N*(u+K)

theorem Near.larger {N u z K L : ℕ} (v : Near N u z K) (l : K≤L) :
    Near N u z L :=
  ⟨v.1,v.2.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem Near.times {N u z K : ℕ} (v : Near N u z K) (t : ℕ) :
    Near N (t*u) (t*z) (t*K) := by
  unfold Near at *
  constructor
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left t v.1
  rw [← mul_add,mul_left_comm N]
  exact Nat.mul_le_mul_left t v.2

theorem Near.plus {N u z K v w T : ℕ} (a : Near N u z K) (b : Near N v w T) :
    Near N (u+v) (z+w) (K+T) := by
  refine ⟨by rw [mul_add]; exact Nat.add_le_add a.1 b.1,?_⟩
  rw [show u+v+(K+T)=u+K+(v+T) by omega,mul_add]
  exact Nat.add_le_add a.2 b.2

theorem aligned (hr : 1<r) (hs : 1<s) (nc : ¬Common r s) (kp : 0<k)
    (xp : 0<x) (lo : k*x≤y) (hi : y≤k*x+k) :
    ∃ a b : ℕ, Near (s^b) x (r^a) 2 ∧ Near (s^b) y (k*r^a) 1 := by
  have ky := (Nat.le_mul_of_pos_right k xp).trans lo
  obtain ⟨a,b,w,z⟩ := locate hr hs nc kp ky
  refine ⟨a,b,⟨?_,?_⟩,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ kp
    have u := Nat.mul_le_mul_right (s^b) lo
    linarith only [u,w]
  · apply Nat.le_of_mul_le_mul_left _ kp
    have u := Nat.mul_le_mul_right (s^b) (show y+1≤k*(x+2) by
      rw [mul_add]; omega)
    linarith only [z,u]
  · rwa [mul_comm]
  rwa [mul_comm (s^b)]

end Greedy.Drift

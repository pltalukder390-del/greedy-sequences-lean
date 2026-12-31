module

public import FollowUp.WideUniform

/-!
# Counts of finite windows and rotation invariance
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Local
abbrev Test (r : ℕ) := (Fin r → Bool) → Bool

variable {r d : ℕ} {f w : ℕ → Bool}

def read (F : Test r) (f : ℕ → Bool) (a : ℕ) :=
  F (fun i => f (a+i.val))

def total (g : ℕ → Bool) (a n : ℕ) :=
  ∑ i ∈ range n, (g (a+i)).toNat

def cyclic (w : ℕ → Bool) (d : ℕ) := ∀ i, w (i+d)=w i

def delta (m n : ℕ) := (m-n)+(n-m)

def error (g : ℕ → Bool) (p d a n : ℕ) :=
  delta (d*total g a n) (p*n)

theorem split (g : ℕ → Bool) (a m n : ℕ) :
    total g a (m+n)=total g a m+total g (a+m) n := by
  simp only [total,sum_range_add,add_assoc]

theorem unit (g : ℕ → Bool) (a : ℕ) : total g a 1=(g a).toNat := by
  simp [total]

theorem size (g : ℕ → Bool) (a n : ℕ) : total g a n≤n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [split,unit]
    cases g (a+n) <;> simp <;> omega

theorem triangle (g : ℕ → Bool) (p d a x y : ℕ) :
    error g p d a (x+y)≤error g p d a x+error g p d (a+x) y := by
  simp only [error,delta,split,mul_add]
  omega

theorem crude (g : ℕ → Bool) {p : ℕ} (b : p≤d) (a n : ℕ) :
    error g p d a n≤d*n := by
  have := Nat.mul_le_mul_left d (size g a n)
  have := Nat.mul_le_mul_right n b
  unfold error delta
  omega

theorem read_periodic (F : Test r) (v : cyclic w d) : cyclic (read F w) d := by
  intro i
  unfold read
  congr 1
  funext j
  rw [add_right_comm,v _]

theorem shifted (v : cyclic w d) (a : ℕ) :
    total w a d=total w 0 d := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have e := split w a d 1
    rw [add_comm d 1,split,unit,unit,v _] at e
    omega

theorem rounds (v : cyclic w d) (a k : ℕ) :
    total w a (d*k)=total w 0 d*k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ,split,ih,shifted v (a+d*k),Nat.mul_succ]

theorem matching (F : Test r) {a t n m : ℕ}
    (h : ∀ i<n, f (a+i)=w (t+i)) (b : m+r≤n) :
    total (read F f) a m=total (read F w) t m := by
  apply sum_congr rfl
  intro i u
  have l := mem_range.mp u
  apply congrArg Bool.toNat
  apply congrArg F
  funext j
  rw [add_assoc,add_assoc,h _ (by omega)]

end Local

end Greedy.DyadicPair

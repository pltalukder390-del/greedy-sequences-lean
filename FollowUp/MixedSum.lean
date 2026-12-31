module

public import FollowUp.MixedRoom

/-!
# Prefix sums and distances to future marks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

def pref (Q : Form) (j : ℕ) : ℤ := ∑ i ∈ range (j+1), Q.c i

def diff (a : ℕ → ℤ) (i : ℕ) := a (i+1)-a i

def loadSum (Q : Form) (a : ℕ → ℤ) (k r : ℕ) : ℤ :=
  ∑ j ∈ range r, pref Q j * diff a (k+j)

variable {Q : Form} {a : ℕ → ℤ} {p : ℤ} {n k : ℕ}

theorem abel (Q : Form) (a : ℕ → ℤ) (k m : ℕ) :
    (∑ i ∈ range m, Q.c i * a (k+i)) =
    (∑ i ∈ range m, Q.c i)*a (k+m) - loadSum Q a k m := by
  unfold loadSum
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ Q.c,sum_range_succ]
    rw [pref,sum_range_succ,show k+m.succ=k+m+1 by omega,diff]
    ring

theorem mark (unit : Q.slope=1) (a : ℕ → ℤ) (k : ℕ) :
    Q.value a k = a (k+Q.d) - loadSum Q a k Q.d := by
  unfold Form.value Form.trial
  rw [abel]
  unfold Form.slope at unit
  linarith [congrArg (fun t => t * a (k+Q.d)) unit]

theorem trial (unit : Q.slope=1) (hd : 0<Q.d) (eq : k+Q.d=n+1)
    (a : ℕ → ℤ) (x : ℤ) :
    Q.trial a k x = a n + Q.last*(x-a n) - loadSum Q a k (Q.d-1) := by
  have id : Q.d=Q.d-1+1 := by omega
  have s := congrArg (fun t : ℤ => t * a n) unit
  unfold Form.slope at s
  unfold Form.trial
  rw [id,sum_range_succ,abel,show k+(Q.d-1)=n by omega]
  rw [id,sum_range_succ] at s
  rw [Nat.add_sub_cancel]
  linarith

theorem spanned (h : StrictMono a) (unit : Q.slope=1)
    (low : ∀ j<Q.d, -p ≤ pref Q j) (k : ℕ) :
    Q.value a k ≤ a (k+Q.d)+p*(a (k+Q.d)-a k) := by
  have v := sum_le_sum (s:=range Q.d) fun j hj =>
    mul_le_mul_of_nonneg_right (low j (mem_range.mp hj))
      (sub_nonneg.mpr (h.monotone (show k+j ≤ k+j+1 by omega)))
  rw [← mul_sum,show (∑ j ∈ range Q.d, (a (k+j+1)-a (k+j)))=a (k+Q.d)-a k by
    simpa only [← Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun j => a (k+j)) Q.d] at v
  rw [mark unit]
  unfold loadSum diff
  linarith

end Greedy.Mixed

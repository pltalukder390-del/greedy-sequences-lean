module

public import FollowUp.DriftDigits
public import FollowUp.DriftAutomatic

/-!
# Reading a digit restriction in a base with a common power
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

namespace Digits
variable {s p r a b n m j d : ℕ}

/-- A bounded suffix table. Only offsets below the power in that row matter. -/
noncomputable def table (s p r a n : ℕ) : Fin a → Fin (r^a) → Bool := by
  classical
  exact fun i z => decide (z.val<r^i.val ∧ Good s p (r^i.val*n+z.val))

theorem row (hr : 1<r) (e : table s p r a n=table s p r a m)
    (l : j<a) (u : d<r^j) :
    Good s p (r^j*n+d) ↔ Good s p (r^j*m+d) := by
  classical
  have lt := u.trans_le (Nat.pow_le_pow_right (by omega : 0<r) l.le)
  have eq := congrFun (congrFun e ⟨j,l⟩) ⟨d,lt⟩
  have t : (d<r^j ∧ Good s p (r^j*n+d)) ↔ (d<r^j ∧ Good s p (r^j*m+d)) :=
    decide_eq_decide.mp eq
  exact ⟨fun z => (t.mp ⟨u,z⟩).2,fun z => (t.mpr ⟨u,z⟩).2⟩

theorem head (hr : 1<r) (pa : 0<a) (e : table s p r a n=table s p r a m) :
    Good s p n ↔ Good s p m := by
  simpa using row hr e pa (show 0<r^0 by simp)

theorem follow (hs : 0<s) (hp : 0<p) (hr : 1<r) (power : r^a=s^b)
    (e : table s p r a n=table s p r a m)
    (digit : Fin r) : table s p r a (r*n+digit.val)=table s p r a (r*m+digit.val) := by
  classical
  funext i z
  unfold table
  apply decide_eq_decide.mpr
  apply and_congr_right
  intro hz
  let u := r^i.val*digit.val+z.val
  have small : u<r^(i.val+1) := by
    have step := Nat.mul_le_mul_left (r^i.val) (show digit.val+1≤r from digit.isLt)
    unfold u
    rw [pow_succ]
    rw [Nat.mul_succ] at step
    omega
  have push (x : ℕ) : r^i.val*(r*x+digit.val)+z.val=r^(i.val+1)*x+u := by
    rw [pow_succ]
    unfold u
    ring
  rw [push,push]
  by_cases l : i.val+1<a
  · exact row hr e l small
  have eq : r^(i.val+1)=s^b := by rw [show i.val+1=a by omega,power]
  rw [eq] at small ⊢
  rw [split hs hp small,split hs hp small,head hr (by omega) e]

theorem automatic (hs : 1<s) (hp : 0<p) (hr : 1<r) (c : Common r s) :
    AutomaticOutput r (dif (count s p)) := by
  classical
  obtain ⟨a,b,hb,power⟩ := c
  have pa : 0<a := by
    by_contra! bad
    rw [show a=0 by omega,pow_zero] at power
    have := Nat.one_lt_pow hb.ne' hs
    omega
  apply output_of_key hr (table s p r a)
  · intro n m e
    rw [dif,dif,step,step,val,val,head hr pa e]
  intro n m e digit
  exact follow (by omega) hp hr power e digit

end Digits

end Greedy.Drift

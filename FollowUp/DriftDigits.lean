module

public import Conjectures.Greedy.Automatic

/-!
# Digit-restricted witnesses for integral multipliers
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

namespace Digits

/-- Zeros to the left of the expansion are allowed. -/
def Good (s p n : ℕ) := ∀ j : ℕ, n/s^j%s<p

noncomputable def val (s p n : ℕ) : ℤ := by
  classical
  exact if Good s p n then 1 else 0

noncomputable def count (s p n : ℕ) : ℤ := ∑ i ∈ range n, val s p i

variable {s p n d : ℕ}

theorem zero (hp : 0<p) : Good s p 0 := by
  intro i
  simpa using hp

theorem append (small : d<s) : Good s p (s*n+d) ↔ Good s p n ∧ d<p := by
  have sp : 0<s := by omega
  have div : (s*n+d)/s=n := by
    rw [add_comm,Nat.add_mul_div_left _ _ sp,Nat.div_eq_of_lt small,zero_add]
  have tail (j : ℕ) : (s*n+d)/s^(j+1)=n/s^j := by
    rw [pow_succ',← Nat.div_div_eq_div_mul,div]
  have low : (s*n+d)/s^0%s=d := by
    rw [pow_zero,Nat.div_one,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  constructor
  · intro h
    refine ⟨fun j => ?_,?_⟩
    · rw [← tail]
      exact h (j+1)
    rw [← low]
    exact h 0
  rintro ⟨h,hd⟩ j
  cases j with
  | zero => rwa [low]
  | succ j => rw [tail]; exact h j

theorem split (sp : 0<s) (hp : 0<p) {b z : ℕ} (hz : z<s^b) :
    Good s p (s^b*n+z) ↔ Good s p n ∧ Good s p z := by
  induction b generalizing z with
  | zero =>
    have lo : z=0 := by rw [pow_zero] at hz; omega
    simp [lo,zero hp]
  | succ b ih =>
    have high : z/s<s^b := by
      rw [Nat.div_lt_iff_lt_mul sp]
      rwa [pow_succ] at hz
    have low := Nat.mod_lt z sp
    have eq : s^(b+1)*n+z=s*(s^b*n+z/s)+z%s := by
      rw [pow_succ',mul_assoc,mul_add,add_assoc,Nat.div_add_mod]
    rw [eq,append low,ih high,and_assoc]
    exact and_congr_right fun _ => (append (n:=z/s) (p:=p) low).symm.trans
      (by rw [Nat.div_add_mod])

theorem bits (s p i : ℕ) : val s p i=0 ∨ val s p i=1 := by
  classical
  unfold val
  split <;> simp

theorem total (hp : p≤s) (n : ℕ) :
    (∑ j ∈ range s, val s p (s*n+j))=(p:ℤ)*val s p n := by
  classical
  have f : (∑ j ∈ range s, val s p (s*n+j))=
      ∑ j ∈ range s, if j<p then val s p n else 0 := by
    refine sum_congr rfl ?_
    intro j hj
    unfold val
    rw [append (mem_range.mp hj)]
    by_cases l : j<p <;> simp [l]
  rw [f,show range s=range (p+(s-p)) by rw [Nat.add_sub_of_le hp],sum_range_add]
  have small : (∑ j ∈ range p, if j<p then val s p n else 0)=(p:ℤ)*val s p n := by
    have e : (∑ j ∈ range p, if j<p then val s p n else 0)=∑ _j ∈ range p, val s p n :=
      sum_congr rfl fun _ h => ite_eq_left (mem_range.mp h)
    rw [e]
    simp
  rw [small]
  simp

theorem step (s p n : ℕ) :
    count s p (n+1)-count s p n=val s p n := by
  unfold count
  rw [sum_range_succ]
  omega

theorem dilation (hp : p≤s) (n : ℕ) :
    count s p (s*n)=(p:ℤ)*count s p n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.mul_succ,count,sum_range_add,total hp]
    change count s p (s*n)+_ = _
    rw [ih,← step s p n]
    ring

theorem powers (hp : p≤s) (pp : 0<p) (j : ℕ) :
    count s p (s^j)=(p:ℤ)^j := by
  induction j with
  | zero =>
    classical
    rw [pow_zero,pow_zero,count,sum_range_one,val,ite_eq_left (zero pp)]
  | succ j ih =>
    rw [pow_succ',dilation hp,ih,pow_succ']

end Digits

end Greedy.Drift

module

public import FollowUp.SuccessiveBalance

/-!
# A restriction modulo six on the shorter length

The balance of the two holes forces the last shared term to have
one of two values. These give the two residue classes 3 and 4.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several

variable {r : ℕ} {b : ℤ → ℤ} {a : ℕ → ℤ} {k : ℤ}
variable {u t w : ℤ}

theorem too_large (pt : 0 < t) (uw : w ≤ u) (wt : t < w)
    (eq : 2*((w-u)+(w-u-t)+w)=(t+u)*(-u+t+1)) : False := by
  have v : 0 ≤ (u-t-1)*(u+t-4) := by
    by_cases h : u=t+1
    · rw [h,show t+1-t-1=0 by omega,zero_mul]
    exact mul_nonneg (by omega) (by omega)
  linarith only [eq,wt,v]

theorem endpoints (pt : 0 < t) (pw : 0 < w) (uw : w ≤ u)
    (eq : 2*((w-u)+w+w)=(t+u)*(-u+t+1)) :
    (t=u-1 ∧ u=3*w) ∨ (t=u ∧ 2*u=3*w) := by
  have lo : u-1 ≤ t := by
    by_contra! lt
    have v : 0 ≤ (u-t-2)*(u+t-1) := mul_nonneg (by omega) (by omega)
    linarith only [eq,pw,v]
  have hi : t ≤ u := by
    by_contra! gt
    have v : 0 ≤ (t-u-1)*(t+u+2) := mul_nonneg (by omega) (by omega)
    linarith only [eq,uw,v]
  rcases (show t=u-1 ∨ t=u by omega) with h|h
  · left
    rw [h] at eq
    exact ⟨h,by linarith only [eq]⟩
  right
  rw [h] at eq
  exact ⟨h,by linarith only [eq]⟩

namespace Crossing

variable (p : Crossing r b k)
include p

theorem below : win r b (k+1) < b (k+r) := by
  by_contra! bad
  have h := bad.lt_of_ne p.unequal
  have v := (p.large h).balance
  have q := win_first r b k
  have u := win_last r b k
  apply too_large p.last p.sum_le h
  rw [neg_neg,← sub_eq_add_neg,← v]
  omega

theorem shape : (b (k+r) = -b k-1 ∧ -b k=3*win r b (k+1)) ∨
    (b (k+r) = -b k ∧ 2*(-b k)=3*win r b (k+1)) := by
  have v := (p.small p.below).balance
  rw [win_first r b k] at v
  apply endpoints p.last p.middle p.sum_le
  rw [sub_neg_eq_add,add_comm (win r b (k+1)) (b k),neg_neg,← sub_eq_add_neg]
  exact v

theorem length : (∃ q : ℕ, 0 < q ∧ r+3=6*q) ∨ (∃ q : ℕ, 0 < q ∧ r+2=6*q) := by
  have v := (p.small p.below).size
  have t := p.middle
  rcases p.shape with h|h
  · exact Or.inl ⟨(win r b (k+1)).toNat,by omega,by omega⟩
  exact Or.inr ⟨(-b k).toNat/3,by omega,by omega⟩

end Crossing

theorem System.mod_six (p : System r b) : r%6=3 ∨ r%6=4 := by
  obtain ⟨c,k,_,v⟩ := p.orient
  rcases v.length with ⟨q,_,h⟩|⟨q,_,h⟩ <;> omega

theorem obstruction (hr : 2 ≤ r) (h : Run (consecutive r) (consecutive (r+1)) a)
    (ev : Trap.Eventual (fun n => Occurs a n)) : r%6=3 ∨ r%6=4 := by
  obtain ⟨b,p⟩ := of_period hr h ev
  exact p.mod_six

theorem four_classes (hr : 2 ≤ r) (h : Run (consecutive r) (consecutive (r+1)) a)
    (h3 : r%6 ≠ 3) (h4 : r%6 ≠ 4) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  intro ev
  exact (obstruction hr h ev).elim h3 h4

end Greedy.Successive

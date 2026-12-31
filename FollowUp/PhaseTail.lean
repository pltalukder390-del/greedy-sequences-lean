module

public import FollowUp.PhaseExtremes
public import FollowUp.PhaseReturns

/-!
# The exact minimum of the discrepancy on the tail starting at three
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem at_zero_mark :
    a (J L a 0)=15*(L:ℤ)+1 ∧ disc L a (a (J L a 0)).toNat=70*(L:ℤ)-30 := by
  obtain ⟨f,g,_⟩ := event r 0
  obtain ⟨u,v,_⟩ := initial r
  constructor
  · rw [f,mark,b,u,show 0+1=1 by decide,v]
    ring
  rw [at_term r,(low_children r).1,g,f,show 0%2=0 by decide]
  push_cast
  ring

theorem at_two : disc L a 2=20*(L:ℤ)-15 := by
  obtain ⟨e,f,_⟩ := initial r
  rw [disc,counted r (i:=0) (by omega) (by change _≤a 1; omega)]
  push_cast
  ring

theorem lower_term (j : ℕ) :
    5*height L a j+20*(L:ℤ)≤disc L a (a j).toNat := by
  rw [at_term r]
  have v := r.inc (show j<j+1 by omega)
  have := mul_le_mul_of_nonneg_left (show 1≤a (j+1)-a j by omega)
    (show 0≤20*(L:ℤ) by omega)
  linarith only [this]

theorem larger (lo : 2≤j) (ne : j≠J L a 0) :
    70*(L:ℤ)-30<disc L a (a j).toNat := by
  rcases low_list r lo with e|e|e|e
  · obtain ⟨u,v,_⟩ := event r 1
    rw [e,at_term r,(low_children r).2,v,u,show 1%2=1 by decide]
    push_cast
    linarith
  · exact (ne e).elim
  · obtain ⟨u,v⟩ := odd_entry r (i:=1) (by decide)
    rw [e,at_term r,u,(low_children r).2,v]
    linarith
  have := lower_term r j
  omega

theorem next_term (p : 3≤n) :
    ∃ j, 2≤j ∧ (n:ℤ)≤a j ∧
      disc L a n=disc L a (a j).toNat+40*L*(a j-n) := by
  obtain ⟨i,u,v⟩ := r.bracket (x:=(n:ℤ)-1) (by omega)
  have ge : 2≤i+1 := by
    by_contra! q
    rw [show i+1=1 by omega,(initial r).2.1] at v
    omega
  refine ⟨i+1,ge,by omega,?_⟩
  rw [disc,disc,before r,Int.toNat_of_nonneg (r.pos (i+1)).le,
    counted r (i:=i) (by omega) (by omega),Nat.cast_add,Nat.cast_one]
  ring

theorem tail_minimum (p : 3≤n) :
    70*(L:ℤ)-30≤disc L a n ∧
    (disc L a n=70*(L:ℤ)-30 ↔ n=15*L+1) := by
  obtain ⟨j,lo,hi,d⟩ := next_term r p
  have ge := mul_nonneg (show 0≤40*(L:ℤ) by omega) (sub_nonneg.mpr hi)
  obtain ⟨e,f⟩ := at_zero_mark r
  have bound : 70*(L:ℤ)-30≤disc L a (a j).toNat := by
    by_cases l : j=J L a 0
    · rw [l,f]
    exact (larger r lo l).le
  refine ⟨by omega,?_,?_⟩
  · intro eq
    have t : j=J L a 0 := by
      by_contra ne
      have := larger r lo ne
      omega
    have z : (n:ℤ)=a j := by
      by_contra ne
      have := mul_pos (show 0<40*(L:ℤ) by omega)
        (show 0<a j-n by omega)
      omega
    rw [t,e] at z
    omega
  intro v
  rwa [show n=(a (J L a 0)).toNat by omega]

theorem positive (p : 2≤n) : 0<disc L a n := by
  rcases eq_or_lt_of_le p with eq|lt
  · rw [← eq,at_two r]; omega
  have := (tail_minimum r lt).1
  omega

theorem strict_count {x : ℤ} (p : 1≤x) :
    40*(L:ℤ)*x<(100*(L:ℤ)-15)*countTerms a x := by
  have f := positive r (n:=(x+1).toNat) (by omega)
  rw [disc,below,Int.toNat_of_nonneg (by omega),add_sub_cancel_right] at f
  linarith

end Greedy.Switch.Phase

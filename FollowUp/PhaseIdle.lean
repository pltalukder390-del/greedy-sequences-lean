module

public import FollowUp.PhaseIndex

/-!
# The count at every multiple of five between events
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

def bonus (a : ℕ → ℤ) (x : ℕ) := 2*below a (5*x)-4*(x:ℤ)

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable {x : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem counted (lo : a i<n) (up : (n:ℤ)≤a (i+1)) :
    below a n=(i:ℤ)+1 :=
  r.count_gap (i:=i) (by omega) (by omega)

theorem right_at (e : (n:ℤ)=a k) : below a n=k := by
  simpa [← e] using before r k

theorem plus_one (e : (n:ℤ)=a k+1) : below a n=(k:ℤ)+1 := by
  have := r.inc (show k<k+1 by omega)
  exact counted r (by omega) (by omega)

/-- Either the grid point is the return position or it lies one unit later. -/
theorem on_grid (p : At a k stable) (low : a k≤5*(x:ℤ))
    (e : ℤ) (side : e=0 ∨ e=1) (multiple : (a k+e)%5=0)
    (clear : Clear L a (a k) (5*(x:ℤ))) :
    5*bonus a x=10*(k:ℤ)-4*a k+6*e := by
  let t := ((5*(x:ℤ)-a k-e)/5).toNat
  have z : a k+5*(t:ℤ)+e=5*(x:ℤ) := by unfold t; omega
  obtain ⟨_,val⟩ := idle r p t (by intro j; have := clear j; omega)
  unfold bonus
  rcases side with he|he
  · rw [right_at r (k:=k+2*t) (by omega)]
    omega
  rw [plus_one r (k:=k+2*t) (by omega)]
  omega

theorem initial_grid (lo : 5≤x) (hi : (x:ℤ)<b L a 0) : bonus a x=4 := by
  obtain ⟨p,e⟩ := at_25 r
  have c : Clear L a (a 12) (5*(x:ℤ)) := by
    intro j
    by_cases t : j=0
    · rw [t,mark]; omega
    have y := apart r (show 0<j by omega)
    unfold mark at y ⊢
    omega
  have := on_grid r p (by omega) 0 (Or.inl rfl) (by omega) c
  omega

theorem resumed (lo : a (lastIdx L a i)≤5*(x:ℤ)) (hi : (x:ℤ)<b L a (i+1)) :
    bonus a x=3*(i:ℤ)+6+↑(i%2:ℕ) := by
  obtain ⟨p,e⟩ := leave r i
  obtain ⟨_,_,f⟩ := arrive r i
  have c := between (i:=i) r (show mark L a i≤a (lastIdx L a i) by split at e <;> omega)
    (show 5*(x:ℤ)<mark L a (i+1) by unfold mark; omega)
  unfold mark at e
  split at e
  next even =>
    have := on_grid r p lo 1 (Or.inr rfl) (by omega) c
    unfold lastIdx span at this e
    rw [ite_eq_left even] at this e
    omega
  next odd =>
    have := on_grid r p lo 0 (Or.inl rfl) (by omega) c
    unfold lastIdx span at this e
    rw [ite_eq_right odd] at this e
    omega

theorem before_grid (lo : 5≤x) (hi : (x:ℤ)<b L a i)
    (far : ∀ j<i, b L a j+9≤x) :
    bonus a x=3*(i:ℤ)+4-↑(i%2:ℕ) := by
  cases i with
  | zero => simpa using initial_grid r lo hi
  | succ i =>
    have l := far i (by omega)
    have e := (leave r i).2
    unfold mark at e
    have := resumed r (i:=i) (x:=x) (by split at e <;> omega) hi
    omega

end Greedy.Switch.Phase

module

public import FollowUp.PhaseIdle

/-!
# The exceptional grid point in the longer gap word
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable {x : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem mark_grid (eq : (x:ℤ)=b L a i) :
    bonus a x=3*(i:ℤ)+4-↑(i%2:ℕ) := by
  have hi := (event r i).hit
  have l := twice_J r i
  have := b_low r i
  obtain ⟨k,e⟩ : ∃ k, J L a i=k+1 := ⟨J L a i-1,by omega⟩
  rw [e] at hi l
  have lo := r.inc (show k<k+1 by omega)
  have ne := missing r i k
  unfold mark at hi ne
  unfold bonus
  rw [counted r (i:=k) (by omega) (by omega)]
  omega

theorem odd_grid (p : i%2=1) (lo : b L a i+5≤x) (hi : (x:ℤ)<b L a i+9) :
    bonus a x=3*(i:ℤ)+7-(if (x:ℤ)=b L a i+5 then 2 else 0) := by
  have t := (odd_word r p).2.2
  obtain ⟨_,y,f⟩ := arrive r i
  rw [ite_eq_right (show i%2≠0 by omega),mark] at y
  rcases (show (x:ℤ)=b L a i+5 ∨ (x:ℤ)=b L a i+6 ∨
    (x:ℤ)=b L a i+7 ∨ (x:ℤ)=b L a i+8 by omega) with z|z|z|z
  · have g := from_trace (n:=12) t (by decide)
    change a (entry L a i+12)=a (entry L a i)+26 at g
    unfold bonus
    rw [right_at r (k:=entry L a i+12) (by omega)]
    split <;> omega
  · have g := from_trace (n:=15) t (by decide)
    change a (entry L a i+15)=a (entry L a i)+31 at g
    unfold bonus
    rw [right_at r (k:=entry L a i+15) (by omega)]
    split <;> omega
  · have g := from_trace (n:=17) t (by decide)
    change a (entry L a i+17)=a (entry L a i)+36 at g
    unfold bonus
    rw [right_at r (k:=entry L a i+17) (by omega)]
    split <;> omega
  · have g := from_trace (n:=19) t (by decide)
    change a (entry L a i+19)=a (entry L a i)+41 at g
    unfold bonus
    rw [right_at r (k:=entry L a i+19) (by omega)]
    split <;> omega

theorem after_grid (lo : b L a i+5≤x) (hi : (x:ℤ)<b L a (i+1)) :
    bonus a x=3*(i:ℤ)+6+↑(i%2:ℕ)-
      (if i%2=1 ∧ (x:ℤ)=b L a i+5 then 2 else 0) := by
  by_cases exc : i%2=1 ∧ (x:ℤ)<b L a i+9
  · rw [odd_grid r exc.1 lo exc.2]
    split <;> split <;> omega
  have h' := (leave r i).2
  unfold mark at h'
  rw [resumed r (i:=i) (x:=x) (by split at h' <;> omega) hi]
  split <;> omega

theorem prior_grid (lo : 5≤x) (hi : (x:ℤ)≤b L a i)
    (far : ∀ j<i, b L a j+9≤x) :
    bonus a x=3*(i:ℤ)+4-↑(i%2:ℕ) := by
  rcases lt_or_eq_of_le hi with lt|eq
  · exact before_grid r lo lt far
  exact mark_grid r eq

end Greedy.Switch.Phase

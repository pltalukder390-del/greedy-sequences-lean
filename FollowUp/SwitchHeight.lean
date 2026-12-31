module

public import FollowUp.SwitchEvent

/-!
# An unbounded height carrying an index under dilation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

def height (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  (20*(L:ℤ)-3)*i-4*b L a i

def shift (L : ℕ) (e : ℕ) : ℤ := 56*(L:ℤ)-12+(3-36*(L:ℤ))*e

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i k : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem twice_J (i : ℕ) :
    2*(J L a i:ℤ)=4*b L a i+4+3*i-↑(i%2:ℕ) := by
  have := b_low r i
  unfold J
  omega

theorem child (i : ℕ) :
    b L a (J L a i)=10*(L:ℤ)*b L a i+L*(3+2*↑(i%2:ℕ)) := by
  obtain ⟨x,y,_⟩ := event r i
  rw [b,x,y,mark]
  ring

theorem dilate (i : ℕ) :
    mark L a (J L a i)=10*(L:ℤ)*(mark L a i+1+↑(i%2:ℕ))+5*L := by
  unfold mark
  rw [child r]
  ring

theorem recurrence (i : ℕ) :
    2*height L a (J L a i)=3*height L a i+shift L (i%2) := by
  unfold height shift
  rw [child r]
  have e := congrArg (fun z : ℤ => (20*(L:ℤ)-3)*z) (twice_J r i)
  linarith only [e]

theorem growth (p : 0≤height L a i) : height L a i<height L a (J L a i) := by
  have e := recurrence r i
  unfold shift at e
  rcases (show i%2=0 ∨ i%2=1 by omega) with t|t <;> rw [t] at e <;>
    push_cast at e <;> linarith

theorem one : height L a 1= -3 := by
  obtain ⟨_,x,y⟩ := initial r
  unfold height b
  change (20*(L:ℤ)-3)*1-4*(L*(a 1+a 2))= -3
  rw [x,y]
  ring

theorem unbounded (n : ℕ) : ∃ i, (n:ℤ)≤height L a i := by
  induction n with
  | zero =>
    have e := recurrence r 1
    rw [one r,show 1%2=1 by decide,shift] at e
    push_cast at e
    exact ⟨J L a 1,by push_cast; linarith⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    have := growth r (show 0≤height L a i by omega)
    exact ⟨J L a i,by omega⟩

end Greedy.Switch

module

public import FollowUp.RaysStep

/-!
# Three descendants of any selected term, equally spaced in height
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def Jump (L : ℕ) (z : ℤ) :=
  if z%2=0 then 88*(L:ℤ)-30 else 132*(L:ℤ)-99

def offset (e v : ℕ) := (if e=0 then 4 else 15)+2*v

theorem triples :
    ∀ v<3, ∀ e<2,
      let w := if e=0 then evenWord else oddWord
      let x := offset e v
      x+1<w.length ∧ (w.take (x+1)).sum=(w.take x).sum+1 ∧
      (w.take (x+2)).sum=(w.take (x+1)).sum+4 ∧
      coeff w e (x+1)=(if e=0 then 88 else 132) := by
  decide +kernel

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}

theorem height_parity (L : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    height L a i%2=↑(i%2:ℕ) := by
  rw [height,sub_mul,mul_assoc]
  omega

theorem endpoint_of_trace {w : List ℕ} (tr : Trace a k w)
    (l : u+1<w.length) (f : (w.take (u+1)).sum=(w.take u).sum+1)
    (g : (w.take (u+2)).sum=(w.take (u+1)).sum+4) :
    Endpoint a (k+(u+1)) := by
  have x := from_trace (n:=u) tr (by omega)
  have y := from_trace (n:=u+1) tr (by omega)
  have z := from_trace (n:=u+2) tr (by omega)
  rw [f] at y
  rw [g,f] at z
  rw [show k+(u+2)=k+(u+1)+1 by omega] at z
  refine ⟨⟨k+u,by omega,?_⟩,?_⟩
  · rw [Nat.add_assoc]; omega
  omega

variable (r : Run (P L h) Q a)
include r

theorem triple (i : ℕ) (lt : v<3) :
    ∃ j, Endpoint a j ∧ 10*(L:ℤ)*a i≤a j ∧ a j+5≤10*(L:ℤ)*(a i+5) ∧
      2*height L a j=3*height L a i+Jump L (height L a i)-12*v := by
  let x := offset (i%2) v
  let w := if i%2=0 then evenWord else oddWord
  let j := entry L a i+(x+1)
  have tr : Trace a (entry L a i) w := by
    unfold w
    split
    next p => exact (even_word r p).2.2
    next => exact (odd_word r (show i%2=1 by omega)).2.2
  have l : x+1<w.length := (triples v lt (i%2) (by omega)).1
  obtain ⟨_,f,g,c⟩ := triples v lt (i%2) (by omega)
  have sc : w.length=span i := by unfold w span; split <;> rfl
  have hi : j<lastIdx L a i := by
    unfold j lastIdx
    rw [← sc]
    exact Nat.add_lt_add_left l _
  refine ⟨j,endpoint_of_trace tr l f g,passed r (by unfold j; omega),reach r hi,?_⟩
  have d := height_word r tr l
  change coeff w (i%2) (x+1)=_ at c
  unfold j
  rw [d,c,Jump,height_parity]
  unfold x offset
  rcases (show i%2=0 ∨ i%2=1 by omega) with t|t <;> rw [t] <;> norm_num <;> ring

end Greedy.Switch.Rays

module

public import FollowUp.SwitchWords

/-!
# Walking between consecutive isolated marks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i k : ℕ}

def Clear (L : ℕ) (a : ℕ → ℤ) (lo hi : ℤ) : Prop :=
  ∀ j, mark L a j≤lo ∨ hi<mark L a j

variable (r : Run (P L h) Q a)
include r

theorem between (low : mark L a i≤a k) {z : ℤ} (hi : z<mark L a (i+1)) :
    Clear L a (a k) z := by
  intro j
  rcases lt_trichotomy j i with l|e|l
  · have := apart r l
    omega
  · rw [e]
    omega
  by_cases e : i+1=j
  · rw [← e]
    omega
  have := apart r (show i+1<j by omega)
  omega

theorem around {m D : ℤ} (eq : a k+m=mark L a i)
    (pos : 0<m) (small : m<50) (endlt : D<m+50) : Mask L a k D m := by
  intro t ht lt
  constructor
  · rintro ⟨j,e⟩
    rcases lt_trichotomy j i with l|e'|l
    · have := apart r l
      omega
    · rw [e'] at e
      omega
    have := apart r l
    omega
  rintro rfl
  exact ⟨i,eq.symm⟩

theorem idle (p : At a k stable) (t : ℕ)
    (c : Clear L a (a k) (a k+5*(t:ℤ))) :
    At a (k+2*t) stable ∧ a (k+2*t)=a k+5*(t:ℤ) := by
  induction t with
  | zero => simpa using p
  | succ t ih =>
    obtain ⟨v,e⟩ := ih (by intro j; have := c j; omega)
    have q : Mask L a (k+2*t) idleWord.sum 0 := by
      change Mask L a (k+2*t) 5 0
      intro z hz lt
      refine ⟨?_,by omega⟩
      rintro ⟨j,ej⟩
      have := c j
      omega
    obtain ⟨p',e',_⟩ := idle_check.sound r v q
    change a (k+2*t+2)=a (k+2*t)+5 at e'
    rw [show k+2*(t+1)=k+2*t+2 by omega]
    exact ⟨p',by omega⟩

theorem rest (p : At a k stable) {d : ℤ} {z : ℤ} (lo : 0≤d)
    (endval : a k+5*d=z) (low : mark L a i≤a k) (high : z<mark L a (i+1)) :
    At a (k+2*d.toNat) stable ∧ a (k+2*d.toNat)=z := by
  have := between r low high
  have e : a k+5*(d.toNat:ℤ)=z := by omega
  rw [← e] at this ⊢
  exact idle r p _ this

/-- The entry into an event is specified by the parity of the mark index. -/
def Boundary (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : Prop :=
  ∃ k, At a k stable ∧
    a k=mark L a i-(if i%2=0 then 5 else 1) ∧
    (k:ℤ)=2*b L a i+i+↑(i/2:ℕ)+↑(i%2:ℕ)

theorem first_boundary : Boundary L a 0 := by
  obtain ⟨p,e⟩ := at_25 r
  let t := (b L a 0-6).toNat
  have lb := b_low r 0
  have z : a 12+5*(t:ℤ)=mark L a 0-5 := by unfold t mark; omega
  have c : Clear L a (a 12) (a 12+5*(t:ℤ)) := by
    intro j
    by_cases hj : j=0
    · rw [hj]
      omega
    have := apart r (show 0<j by omega)
    omega
  obtain ⟨p',e'⟩ := idle r p t c
  refine ⟨_,p',?_,?_⟩
  · simpa using e'.trans z
  unfold t
  omega

end Greedy.Switch

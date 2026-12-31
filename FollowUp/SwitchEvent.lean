module

public import FollowUp.SwitchIdle

/-!
# Alternating marks, their output positions and the sharp gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

def J (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℕ :=
  (2*b L a i+2+i+↑(i/2:ℕ)).toNat

structure Event (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : Prop where
  hit : a (J L a i)=mark L a i+1
  after : a (J L a i+1)=mark L a i+2+2*↑(i%2:ℕ)
  sharp : i%2=0 → ∃ j, a (j+1)-a j=5

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i k : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem even_advance (p : At a k stable) (e : a k=mark L a i-5)
    (idx : (k:ℤ)=2*b L a i+i+↑(i/2:ℕ)) (par : i%2=0) :
    Boundary L a (i+1) ∧ Event L a i := by
  have q : Mask L a k evenWord.sum 5 :=
    around (i:=i) r (by omega) (by decide) (by decide) (by decide)
  obtain ⟨u,y,t⟩ := even_check.sound r p q
  change At a (k+10) stable at u
  change a (k+10)=a k+24 at y
  have gap := b_gap r (show i<i+1 by omega)
  let d := b L a (i+1)-b L a i-4
  have z := rest (i:=i) r u (d:=d) (z:=mark L a (i+1)-1)
    (by unfold d; omega) (by unfold d; unfold mark at e ⊢; omega) (by omega) (by omega)
  constructor
  · refine ⟨_,z.1,?_,?_⟩
    · rw [ite_eq_right (show (i+1)%2≠0 by omega)]
      exact z.2
    unfold d
    omega
  rw [evenWord,Trace,Trace,Trace] at t
  have f : a (k+1)=a k+1 := t.1
  have g : a (k+2)=a (k+1)+5 := t.2.1
  have l : a (k+3)=a (k+2)+1 := t.2.2.1
  have j : J L a i=k+2 := by unfold J; omega
  refine ⟨?_,?_,fun _ => ⟨k+1,?_⟩⟩
  · rw [j]; omega
  · rw [j,show k+2+1=k+3 by omega]; omega
  rw [show k+1+1=k+2 by omega]
  omega

theorem odd_advance (p : At a k stable) (e : a k=mark L a i-1)
    (idx : (k:ℤ)=2*b L a i+i+↑(i/2:ℕ)+1) (par : i%2=1) :
    Boundary L a (i+1) ∧ Event L a i := by
  have q : Mask L a k oddWord.sum 1 :=
    around (i:=i) r (by omega) (by decide) (by decide) (by decide)
  obtain ⟨u,y,t⟩ := odd_check.sound r p q
  change At a (k+21) stable at u
  change a (k+21)=a k+46 at y
  have gap := b_gap r (show i<i+1 by omega)
  let d := b L a (i+1)-b L a i-10
  have z := rest (i:=i) r u (d:=d) (z:=mark L a (i+1)-5)
    (by unfold d; omega) (by unfold d; unfold mark at e ⊢; omega) (by omega) (by omega)
  constructor
  · refine ⟨_,z.1,?_,?_⟩
    · rw [ite_eq_left (show (i+1)%2=0 by omega)]
      exact z.2
    unfold d
    omega
  rw [oddWord,Trace,Trace] at t
  have f : a (k+1)=a k+2 := t.1
  have g : a (k+2)=a (k+1)+3 := t.2.1
  have j : J L a i=k+1 := by unfold J; omega
  refine ⟨?_,?_,by omega⟩
  · rw [j]; omega
  rw [j,show k+1+1=k+2 by omega]
  omega

theorem advance (u : Boundary L a i) : Boundary L a (i+1) ∧ Event L a i := by
  obtain ⟨k,p,e,n⟩ := u
  split at e
  next he => exact even_advance r p e (by omega) he
  next he => exact odd_advance r p e (by omega) (by omega)

theorem boundary (i : ℕ) : Boundary L a i := by
  induction i with
  | zero => exact first_boundary r
  | succ i ih => exact (advance r ih).1

theorem event (i : ℕ) : Event L a i := (advance r (boundary r i)).2

theorem gaps (k : ℕ) : a (k+1)-a k≤5 := by
  obtain ⟨_,u,_,idx⟩ := boundary r k
  have := b_low r k
  exact u.bound k (by omega)

theorem sharp_gap : (∀ k, a (k+1)-a k≤5) ∧ ∃ j, a (j+1)-a j=5 :=
  ⟨gaps r,(event r 0).sharp rfl⟩

theorem parity (i : ℕ) : Occurs a (mark L a i+2) ↔ i%2=0 := by
  obtain ⟨lo,hi,_⟩ := event r i
  constructor
  · rintro ⟨k,e⟩
    rcases le_or_gt k (J L a i) with b|b
    · have := r.inc.monotone b
      omega
    have := r.inc.monotone (show J L a i+1≤k by omega)
    omega
  exact fun p => ⟨J L a i+1,by omega⟩

end Greedy.Switch

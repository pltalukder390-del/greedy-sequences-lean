module

public import FollowUp.PhaseIndex

/-!
# Height decreases by at least three on each idle step
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}

theorem descent (p : a k+5≤a (k+1+1)) : height L a (k+1)+3≤height L a k := by
  have u := mul_le_mul_of_nonneg_left p (Int.natCast_nonneg L)
  unfold height b
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [u]

variable (r : Run (P L h) Q a)
include r

theorem idle_height (p : At a k stable) (t : ℕ)
    (c : Clear L a (a k) (a k+5*(t:ℤ))) (lo : k≤j) (hi : j≤k+2*t) :
    height L a (k+2*t)+3*((k:ℤ)+2*t-j)≤height L a j := by
  induction t with
  | zero =>
    have eq : j=k := by omega
    rw [eq]
    simp
  | succ t ih =>
    have short : Clear L a (a k) (a k+5*(t:ℤ)) := by intro x; have := c x; omega
    obtain ⟨v,e⟩ := idle r p t short
    have q : Mask L a (k+2*t) idleWord.sum 0 := by
      change Mask L a (k+2*t) 5 0
      intro z hz lt
      refine ⟨?_,by omega⟩
      rintro ⟨x,ex⟩
      have := c x
      omega
    obtain ⟨_,f,tr⟩ := idle_check.sound r v q
    change a (k+2*t+1+1)=a (k+2*t)+5 at f
    have g := from_trace (n:=1) tr (by decide)
    change a (k+2*t+1)=a (k+2*t)+1 at g
    have v1 := descent (L:=L) (le_of_eq f.symm)
    have next := r.inc (show k+2*t+1+1<k+2*t+1+1+1 by omega)
    have v2 := descent (L:=L) (a:=a) (k:=k+2*t+1) (by omega)
    rw [show k+2*(t+1)=k+2*t+1+1 by omega]
    by_cases u : j≤k+2*t
    · have := ih short u
      omega
    rcases (show j=k+2*t+1 ∨ j=k+2*t+1+1 by omega) with x|x <;> rw [x] <;> omega

def opening (L : ℕ) (a : ℕ → ℤ) : ℕ → ℕ
  | 0 => 12
  | i+1 => lastIdx L a i

theorem resting (i : ℕ) :
    At a (opening L a i) stable ∧
    Clear L a (a (opening L a i)) (a (entry L a i)) ∧
    ∃ t : ℕ, a (entry L a i)=a (opening L a i)+5*(t:ℤ) := by
  obtain ⟨_,e,_⟩ := arrive r i
  cases i with
  | zero =>
    rw [opening]
    obtain ⟨p,w⟩ := at_25 r
    rw [ite_eq_left (by decide : 0%2=0)] at e
    refine ⟨p,?_,(b L a 0-6).toNat,?_⟩
    · intro x
      by_cases hx : x=0
      · rw [hx]; omega
      have := apart r (show 0<x by omega)
      omega
    unfold mark at e
    have := b_low r 0
    omega
  | succ i =>
    rw [opening]
    obtain ⟨p,w⟩ := leave r i
    have clear := between (i:=i) r (show mark L a i≤a (lastIdx L a i) by split at w <;> omega)
      (show a (entry L a (i+1))<mark L a (i+1) by split at e <;> omega)
    refine ⟨p,clear,((a (entry L a (i+1))-a (lastIdx L a i))/5).toNat,?_⟩
    have := r.inc.monotone (ordered r i)
    unfold mark at e w
    split at e <;> split at w <;> omega

theorem resting_height (lo : opening L a i≤j) (hi : j≤entry L a i) :
    height L a (entry L a i)+3*((entry L a i:ℤ)-j)≤height L a j := by
  obtain ⟨p,c,t,f⟩ := resting r i
  rw [f] at c
  have eq := r.inc.injective (f.trans (idle r p t c).2.symm)
  rw [eq] at hi ⊢
  push_cast
  exact idle_height r p t c lo hi

end Greedy.Switch.Phase

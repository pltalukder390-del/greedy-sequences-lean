module

public import FollowUp.PhaseResult

/-!
# Two digits on a forward-invariant collection of thresholds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def firstDigit (L : ℕ) : ℤ := if L=5 then 2 else 3

def Good (L : ℕ) (a : ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ i, a (i+1)=n ∧ (L=5 → a i+1=n)

def Endpoint (a : ℕ → ℤ) (j : ℕ) : Prop :=
  (∃ i, j=i+1 ∧ a (i+1)=a i+1) ∧ a (j+1)=a j+4

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}

theorem Endpoint.good (p : Endpoint a j) (e : a j=n) : Good L a n := by
  obtain ⟨⟨i,f,g⟩,_⟩ := p
  subst j
  exact ⟨i,e,fun _ => g.symm.trans e⟩

variable (r : Run (P L h) Q a)
include r

theorem good_digit (p : Good L a n) :
    remainder L a n=firstDigit L ∨ remainder L a n=firstDigit L+1 := by
  obtain ⟨i,e,f⟩ := p
  have l := r.inc (show i<i+1 by omega)
  rw [exact_remainder r (i:=i) (by omega) (by omega)]
  have g : 0<mid a i n := by unfold mid; omega
  rw [rule,ite_eq_right (not_le_of_gt g),firstDigit]
  unfold mid
  split <;> split <;> omega

theorem at_point (ne : L≠5) (lt : 2≤n) (e : a k=n) : Good L a n := by
  cases k with
  | zero => rw [r.first] at e; omega
  | succ k => exact ⟨k,e,fun t => (ne t).elim⟩

theorem room_after (e : a (i+1)=n) :
    (↑(10*L*n:ℕ):ℤ)+25≤mark L a (i+1) ∧
    mark L a i+25≤(↑(10*L*n:ℕ):ℤ) := by
  have f := r.inc (show i<i+1 by omega)
  have g := r.inc (show i+1<i+1+1 by omega)
  have x := mul_le_mul_of_nonneg_left
    (show a (i+1)+1≤a (i+1+1) by omega) (Int.natCast_nonneg L)
  have y := mul_le_mul_of_nonneg_left
    (show a i+1≤a (i+1) by omega) (Int.natCast_nonneg L)
  unfold mark b
  rw [e] at x y ⊢
  push_cast
  constructor <;> linarith

theorem forward_even (e : a (i+1)=n) (par : i%2=0) : Good L a (10*L*n) := by
  obtain ⟨p,f⟩ := leave r i
  rw [ite_eq_left par] at f
  obtain ⟨lo,hi⟩ := room_after r e
  let k := lastIdx L a i
  let t := ((↑(10*L*n:ℕ)-mark L a i-20)/5 : ℤ).toNat
  have u : a k+5*(t:ℤ)+1=↑(10*L*n:ℕ) := by
    unfold t k
    unfold mark at f hi ⊢
    push_cast at hi ⊢
    rw [mul_assoc (10:ℤ)] at hi ⊢
    omega
  have c := between r (i:=i) (k:=k) (by unfold k; omega)
    (show a k+5*(t:ℤ)+5<mark L a (i+1) by omega)
  obtain ⟨s,v⟩ := idle r p t (by intro j; have := c j; unfold k at *; omega)
  have fwd : Mask L a (k+2*t) idleWord.sum 0 := by
    change Mask L a (k+2*t) 5 0
    intro z hz lt
    refine ⟨?_,by omega⟩
    rintro ⟨j,ej⟩
    have := c j
    unfold k at *
    omega
  have g := from_trace (n:=1) (idle_check.sound r s fwd).2.2 (by decide)
  change a (k+2*t+1)=a (k+2*t)+1 at g
  change a (k+2*t)=a k+5*(t:ℤ) at v
  exact ⟨k+2*t,by omega,fun _ => by omega⟩

theorem forward_odd (e : a (i+1)=n) (f : L=5 → a i+1=n)
    (par : i%2=1) : Good L a (10*L*n) := by
  obtain ⟨p,y,z⟩ := odd_word r par
  obtain ⟨lo,hi⟩ := room_after r e
  let k := entry L a i
  have z25 : (↑(10*L*n:ℕ):ℤ)=mark L a i+25 ↔ L=5 := by
    constructor
    · intro eq
      have fs := r.inc (show i<i+1 by omega)
      have d := mul_le_mul_of_nonneg_left (show a i+1≤(n:ℤ) by omega)
        (Int.natCast_nonneg L)
      unfold mark b at eq
      rw [e] at eq
      push_cast at eq
      have : (L:ℤ)≤5 := by linarith only [eq,d]
      omega
    intro l
    have u := f l
    unfold mark b
    rw [e]
    push_cast
    rw [l]; push_cast
    linarith only [u]
  have v := (arrive r i).2.1
  rw [ite_eq_right (show i%2≠0 by omega)] at v
  change a k=mark L a i-1 at v
  by_cases eq : L=5
  · have w := z25.mpr eq
    have t := from_trace (n:=11) z (by decide)
    have u := from_trace (n:=12) z (by decide)
    change a (k+11)=a k+25 at t
    change a (k+11+1)=a k+26 at u
    exact ⟨k+11,by omega,fun _ => by omega⟩
  have far : 2≤10*L*n := by have := b_low r i; unfold mark at hi; omega
  have div : (↑(10*L*n:ℕ)-mark L a i:ℤ)%5=0 := by
    unfold mark
    push_cast
    rw [mul_assoc (10:ℤ)]
    omega
  by_cases near : (↑(10*L*n:ℕ):ℤ)<mark L a i+45
  · rcases (show (↑(10*L*n:ℕ):ℤ)=mark L a i+30 ∨ (↑(10*L*n:ℕ):ℤ)=mark L a i+35 ∨
        (↑(10*L*n:ℕ):ℤ)=mark L a i+40 by omega) with t|t|t
    · have u := from_trace (n:=15) z (by decide)
      change a (k+15)=a k+31 at u
      exact at_point r eq far (k:=k+15) (by omega)
    · have u := from_trace (n:=17) z (by decide)
      change a (k+17)=a k+36 at u
      exact at_point r eq far (k:=k+17) (by omega)
    have u := from_trace (n:=19) z (by decide)
    change a (k+19)=a k+41 at u
    exact at_point r eq far (k:=k+19) (by omega)
  let d := ((↑(10*L*n:ℕ)-mark L a i-45)/5 : ℤ)
  have v' := rest r (i:=i) p (z:=↑(10*L*n:ℕ)) (d:=d) (by unfold d; omega)
    (by unfold d; omega) (by omega) (by omega)
  exact at_point r eq far v'.2

theorem forward (p : Good L a n) : Good L a (10*L*n) := by
  obtain ⟨i,e,f⟩ := p
  rcases (show i%2=0 ∨ i%2=1 by omega) with t|t
  · exact forward_even r e t
  exact forward_odd r e f t

end Greedy.Switch.Rays

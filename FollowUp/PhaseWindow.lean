module

public import FollowUp.PhaseIndex

/-!
# The least height in either finite event word
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

def pairAt (w : List ℕ) (u : ℕ) : ℤ :=
  ↑(w.take u).sum+↑(w.take (u+1)).sum

def coeff (w : List ℕ) (e u : ℕ) : ℤ :=
  80-44*(e:ℤ)+40*u-8*pairAt w u

theorem event_tables :
    (∀ u < evenWord.length, u≠2 → 56≤coeff evenWord 0 u ∧
      6*(u:ℤ)≤5*(coeff evenWord 0 u-56)+6) ∧
    (∀ u < oddWord.length, u≠1 → 20≤coeff oddWord 1 u ∧
      6*(u:ℤ)+3≤5*(coeff oddWord 1 u-20)+(if u=0 then 3 else -3)) := by
  decide +kernel

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}

theorem pair_trace {w : List ℕ} (t : Trace a k w) (l : n<w.length) :
    a (k+n)+a (k+n+1)=2*a k+pairAt w n := by
  rw [from_trace t (Nat.le_of_lt l),Nat.add_assoc,from_trace t l]
  unfold pairAt
  ring

variable (r : Run (P L h) Q a)
include r

theorem height_word {w : List ℕ} (t : Trace a (entry L a i) w) (l : n<w.length) :
    2*height L a (entry L a i+n)=3*height L a i+
      (L:ℤ)*coeff w (i%2) n-(6*n+3*↑(i%2:ℕ)) := by
  obtain ⟨_,q,idx⟩ := arrive r i
  have pos : a (entry L a i)=5*b L a i-(5-4*↑(i%2:ℕ)) := by
    unfold mark at q
    split at q <;> omega
  have two : 2*(entry L a i:ℤ)=4*b L a i+3*i+↑(i%2:ℕ) := by omega
  have e := congrArg (fun z : ℤ => (20*(L:ℤ)-3)*z) two
  unfold height coeff
  rw [b,pair_trace t l,pos,Nat.cast_add]
  linarith only [e]

theorem strict_minimum (ne : j≠J L a i) (lo : entry L a i≤j) (hi : j<lastIdx L a i) :
    height L a (J L a i)+(if i%2=1 ∧ j≠entry L a i then 6 else 3)≤height L a j := by
  have a0 := (arrive r i).2.2
  have a1 := twice_J r i
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  have e := recurrence r i
  unfold lastIdx span at hi
  unfold shift at e
  split at hi
  next p =>
    have l : u<evenWord.length := Nat.lt_of_add_lt_add_left hi
    obtain ⟨z,t⟩ := event_tables.1 u l (by omega)
    have f := height_word r (even_word r p).2.2 l
    rw [p] at f e
    push_cast at f e
    have g := mul_le_mul_of_nonneg_left (show 5≤(L:ℤ) by omega)
      (sub_nonneg.mpr z)
    rw [ite_eq_right (by omega)]
    linarith only [t,g,f,e]
  next p =>
    have o : i%2=1 := by omega
    have l : u<oddWord.length := Nat.lt_of_add_lt_add_left hi
    obtain ⟨z,t⟩ := event_tables.2 u l (by omega)
    have f := height_word r (odd_word r o).2.2 l
    rw [o] at f e
    push_cast at f e
    have g := mul_le_mul_of_nonneg_left (show 5≤(L:ℤ) by omega)
      (sub_nonneg.mpr z)
    by_cases z : u=0
    · rw [ite_eq_left z] at t
      rw [ite_eq_right (by omega)]
      linarith only [t,g,f,e]
    rw [ite_eq_right z] at t
    rw [ite_eq_left (by omega)]
    linarith only [t,g,f,e]

theorem minimum (lo : entry L a i≤j) (hi : j<lastIdx L a i) :
    height L a (J L a i)≤height L a j := by
  by_cases e : j=J L a i
  · exact le_of_eq (congrArg (height L a) e.symm)
  have := strict_minimum r e lo hi
  split at this <;> omega

end Greedy.Switch.Phase

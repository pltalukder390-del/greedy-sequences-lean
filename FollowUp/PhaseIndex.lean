module

public import FollowUp.DriftResult

/-!
# Explicit indices at entry and exit of each mark interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

def entry (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℕ :=
  (2*b L a i+i+↑(i/2:ℕ)+↑(i%2:ℕ)).toNat

def span (i : ℕ) : ℕ := if i%2=0 then 10 else 21

def lastIdx (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℕ := entry L a i+span i

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}

theorem from_trace {w : List ℕ} (t : Trace a k w) (l : n≤w.length) :
    a (k+n)=a k+(↑(w.take n).sum:ℤ) := by
  induction w generalizing k n with
  | nil =>
    have e : n=0 := by simpa using l
    simp [e]
  | cons d w ih =>
    rw [Trace] at t
    cases n with
    | zero => simp
    | succ n =>
      have m : n≤w.length := by rw [List.length_cons] at l; omega
      rw [show k+(n+1)=k+1+n by omega,ih t.2 m,t.1,List.take_succ_cons,
        List.sum_cons,Nat.cast_add,add_assoc]

variable (r : Run (P L h) Q a)
include r

theorem arrive (i : ℕ) :
    At a (entry L a i) stable ∧
    a (entry L a i)=mark L a i-(if i%2=0 then 5 else 1) ∧
    (entry L a i:ℤ)=2*b L a i+i+↑(i/2:ℕ)+↑(i%2:ℕ) := by
  obtain ⟨k,p,u,e⟩ := boundary r i
  have eq : entry L a i=k := by unfold entry; omega
  rw [eq]
  exact ⟨p,u,e⟩

theorem even_word (p : i%2=0) :
    At a (entry L a i+10) stable ∧ a (entry L a i+10)=mark L a i+19 ∧
    Trace a (entry L a i) evenWord := by
  obtain ⟨u,e,_⟩ := arrive r i
  rw [ite_eq_left p] at e
  have q : Mask L a (entry L a i) evenWord.sum 5 :=
    around (i:=i) r (by omega) (by decide) (by decide) (by decide)
  obtain ⟨v,z,t⟩ := even_check.sound r u q
  change a (entry L a i+10)=a (entry L a i)+24 at z
  exact ⟨v,by omega,t⟩

theorem odd_word (p : i%2=1) :
    At a (entry L a i+21) stable ∧ a (entry L a i+21)=mark L a i+45 ∧
    Trace a (entry L a i) oddWord := by
  obtain ⟨u,e,_⟩ := arrive r i
  rw [ite_eq_right (show i%2≠0 by omega)] at e
  have q : Mask L a (entry L a i) oddWord.sum 1 :=
    around (i:=i) r (by omega) (by decide) (by decide) (by decide)
  obtain ⟨v,z,t⟩ := odd_check.sound r u q
  change a (entry L a i+21)=a (entry L a i)+46 at z
  exact ⟨v,by omega,t⟩

theorem leave (i : ℕ) : At a (lastIdx L a i) stable ∧
    a (lastIdx L a i)=mark L a i+(if i%2=0 then 19 else 45) := by
  unfold lastIdx span
  split
  next e => exact ⟨(even_word r e).1,(even_word r e).2.1⟩
  next e =>
    have p : i%2=1 := by omega
    exact ⟨(odd_word r p).1,(odd_word r p).2.1⟩

theorem ordered (i : ℕ) : lastIdx L a i≤entry L a (i+1) := by
  obtain ⟨_,x⟩ := leave r i
  obtain ⟨_,y,_⟩ := arrive r (i+1)
  have := apart r (show i<i+1 by omega)
  apply r.inc.le_iff_le.mp
  split at x <;> split at y <;> omega

end Greedy.Switch.Phase

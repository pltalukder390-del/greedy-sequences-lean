module

public import FollowUp.NineTrace

/-!
# An increasing enumeration and the distances to the next two terms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

def term (s : ℕ → Cell) : ℕ → ℕ
  | 0 => 1
  | i+1 => term s i+(s (term s i)).right

def listOf (s : ℕ → Cell) (i : ℕ) : ℤ := term s i

namespace Trace

variable {p : Spec} {s : ℕ → Cell} {x n i j : ℕ}

theorem right (h : Trace p s) (n : ℕ) : 0<(s n).right ∧ (s n).right≤p.G :=
  ⟨(h.ok n).2.1,(h.ok n).2.2.1⟩

theorem order (h : Trace p s) : StrictMono (term s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [term]
  exact Nat.lt_add_of_pos_right (h.right _).1

theorem pos (h : Trace p s) (i : ℕ) : 0<term s i :=
  lt_of_lt_of_le (show 0<term s 0 by simp [term]) (h.order.monotone (Nat.zero_le i))

theorem step (h : Trace p s) (n : ℕ) :
    (s n).right=(if (s (n+1)).take then 1 else 1+(s (n+1)).right) :=
  (h.link n).2.2.1

theorem advance (h : Trace p s) (x : ℕ) : (s (x+(s x).right)).take=true := by
  generalize e : (s x).right=m
  induction m generalizing x with
  | zero => have := h.right x; omega
  | succ m ih =>
    have g := h.step x
    split at g
    next t =>
      rw [←e,g]
      exact t
    next t =>
      rw [show x+m.succ=(x+1)+m by omega]
      exact ih _ (by omega)

theorem taken (h : Trace p s) (i : ℕ) : (s (term s i)).take=true := by
  cases i with
  | zero =>
    have := h.advance 0
    rwa [h.start.2.2.2.1,zero_add] at this
  | succ i => rw [term]; exact h.advance _

theorem interior (h : Trace p s) (l : x≤n) (u : n<x+(s x).right) :
    n+(s n).right=x+(s x).right ∧ (x<n → (s n).take=false) ∧
    (p.pos=.allThree → (s n).jump=(s x).jump) := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨rfl,by omega,fun _ => rfl⟩
  | succ n l ih =>
    obtain ⟨e,_,t⟩ := ih (by omega)
    have f := h.step n
    have b : (s (n+1)).take=false := by
      split at f
      next => omega
      next w => exact Bool.eq_false_iff.mpr w
    rw [b] at f
    simp only [Bool.false_eq_true,ite_false] at f
    refine ⟨by omega,fun _ => b,fun z => ?_⟩
    have v := (h.link n).2.2.2.1 z
    simp only [b,Bool.false_eq_true,ite_false] at v
    exact v.symm.trans (t z)

theorem at_cut (h : Trace p s) (l : term s i≤n) (u : n<term s (i+1)) :
    n+(s n).right=term s (i+1) ∧ ((s n).take=true ↔ term s i=n) ∧
    (p.pos=.allThree → (s n).jump=(s (term s (i+1))).right) := by
  rw [term] at u
  obtain ⟨e,b,v⟩ := h.interior l u
  refine ⟨e,?_,?_⟩
  · exact ⟨fun t => le_antisymm l (le_of_not_gt fun g => Bool.noConfusion (t.symm.trans (b g))),
      fun t => t ▸ h.taken i⟩
  intro z
  have l' : term s i≤term s (i+1)-1 := by rw [term]; omega
  have u' : term s (i+1)-1 < term s i+(s (term s i)).right := by
    have := h.pos (i+1)
    rw [term] at this ⊢
    omega
  have w := (h.interior l' u').2.2 z
  have k := (h.link (term s (i+1)-1)).2.2.2.1 z
  rw [Nat.sub_add_cancel (h.pos _),h.taken,ite_eq_left rfl] at k
  exact (v z).trans (w.symm.trans k)

end Trace

end Greedy.Ternary

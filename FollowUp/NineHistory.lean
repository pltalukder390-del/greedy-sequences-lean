module

public import FollowUp.NineTerms

/-!
# Both sides of a cut through the increasing enumeration
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {x n i j : ℕ}

theorem cover (h : Trace p s) (l : 0<n) : ∃ i, term s i ≤ n ∧ n < term s (i+1) := by
  have b : ∃ i, n<term s i := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _) (h.order.id_le _)⟩
  let k := Nat.find b
  have hi : n<term s k := Nat.find_spec b
  have pk : k≠0 := by
    intro e
    rw [e,term] at hi
    omega
  refine ⟨k-1,?_,by rwa [Nat.sub_add_cancel (by omega : 1≤k)]⟩
  by_contra! bad
  have v : k≤k-1 := Nat.find_min' b bad
  omega

theorem image (h : Trace p s) : (s x).take=true ↔ ∃ i, term s i=x := by
  constructor
  · intro t
    have l : 0<x := Nat.pos_of_ne_zero (fun e => by rw [e,h.start.1] at t; contradiction)
    obtain ⟨i,u,v⟩ := h.cover l
    exact ⟨i,(h.at_cut u v).2.1.mp t⟩
  rintro ⟨i,rfl⟩
  exact h.taken i

theorem bit (h : Trace p s) (x : ℕ) : (s x).take=true ↔ Occurs (listOf s) x := by
  rw [h.image]
  simp [Occurs,listOf]

theorem age_one (h : Trace p s) : (s 1).age=0 := by
  have e := (h.link 0).1
  simpa [Cell.ageOut,h.start.1,h.start.2.1] using e

theorem at_right (h : Trace p s) (l : term s i<n) (u : n≤term s (i+1)) :
    (s n).age=n-term s i ∧ (p.prev=true → (s n).gap=(s (term s i)).age) := by
  change term s i+1≤n at l
  induction n,l using Nat.le_induction with
  | base =>
    have w := (h.link (term s i)).1
    have g := (h.link (term s i)).2.1
    simp only [Cell.ageOut,Cell.gapOut,h.taken,ite_true] at w g
    exact ⟨by omega,g⟩
  | succ n l ih =>
    obtain ⟨e,v⟩ := ih (by omega)
    have b : (s n).take≠true := mt (h.at_cut (i:=i) (by omega) (by omega : n<term s (i+1))).2.1.mp
      (by omega)
    have z := (h.link n).1
    have g := (h.link n).2.1
    simp only [Cell.ageOut,Cell.gapOut,ite_eq_right b,ite_eq_right
      (show (s n).age≠0 by omega)] at z g
    exact ⟨by omega,fun t => (g t).trans (v t)⟩

theorem age_term (h : Trace p s) (i : ℕ) :
    (s (term s (i+1))).age=term s (i+1)-term s i :=
  (h.at_right (h.order (show i<i+1 by omega)) le_rfl).1

theorem never_zero (h : Trace p s) (n : ℕ) (f : (s n).take=false) (g : (s n).age=0) : n=0 := by
  by_contra ne
  obtain ⟨i,l,u⟩ := h.cover (Nat.pos_of_ne_zero ne)
  have t : term s i≠n := fun e => by have := (h.at_cut l u).2.1.mpr e; simp [f] at this
  have := (h.at_right (show term s i<n by omega) u.le).1
  omega

theorem flags (h : Trace p s) (law : Predictions p s) {j : ℕ} (u : j<3) (z : 0<3*n+j) :
    (s (3*n+j)).take=true ↔ ¬(s n).cross p j ∧ (s (3*n+j)).denied p=false := by
  rcases law n j u with ⟨a,b,c⟩|g
  · have := h.never_zero _ a b
    omega
  exact g

end Trace

end Greedy.Ternary

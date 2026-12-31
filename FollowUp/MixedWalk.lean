module

public import FollowUp.MixedBoard

/-!
# Interpreting graph paths and individual candidate tests
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

namespace Board

/-- The state at index one represents the first jump, from 1 to 2. -/
inductive Walk (B : Board) (a : ℕ → ℤ) : ℕ → ℕ → Prop
  | base : Walk B a 1 B.start
  | step {i p k q : ℕ} (prefixPath : Walk B a i p)
      (term : a (i+1)=a i+k) (move : B.Edge p k q) : Walk B a (i+1) q

variable {B : Board} {a : ℕ → ℤ} {i j p q k x y : ℕ} {v : ℤ}

theorem Walk.positive (h : B.Walk a i p) : 0<i := by
  cases h with
  | base => decide
  | step => omega

theorem Walk.earlier (h : B.Walk a i p) (hj : 0<j) (lt : j≤i) :
    ∃ q, B.Walk a j q := by
  induction h with
  | base =>
    rw [show j=1 by omega]
    exact ⟨_,.base⟩
  | @step i p k q h eq e ih =>
    rcases lt_or_eq_of_le lt with l|rfl
    · exact ih (by omega)
    exact ⟨q,h.step eq e⟩

theorem Walk.last (h : B.Walk a i p) (r : Pathway a) (b : B.Valid)
    (second : a 1=2) :
    0<B.len p ∧ B.len p≤9 ∧ a i=a (i-1)+↑(B.len p) := by
  cases h with
  | base => rw [b.base.2.2.1,second,Nat.sub_self,r.first]; decide
  | step _ eq e =>
    rw [e.2.2.1,Nat.add_sub_cancel]
    exact ⟨e.1,e.2.1,eq⟩

/-- At position v, all terms through v have been read. The current
state is in the high part and the distance since that term in the low part. -/
def At (B : Board) (a : ℕ → ℤ) (v : ℤ) (x : ℕ) :=
  ∃ i, B.Walk a i (x/16) ∧ Pending a i (B.mask (x/16)) ∧
    a i + ↑(x%16)=v ∧ v<a (i+1)

theorem At.skip (atV : B.At a v x) (age : x%16<15)
    (off : ∀ j, a j≠v+1) : B.At a (v+1) (x+1) := by
  obtain ⟨i,h,p,eq,hi⟩ := atV
  have ne := off (i+1)
  rw [At,show (x+1)/16=x/16 by omega]
  exact ⟨i,h,p,by omega,by omega⟩

theorem At.move (atV : B.At a v x) (r : Pathway a)
    (no : ∀ j, markP a j≠v+1) (step : B.Move x y) :
    B.At a (v+1) y := by
  obtain ⟨i,h,p,eq,hi⟩ := atV
  obtain ⟨_,age,run⟩ := step
  have update : a i+↑(x%16+1)=v+1 := by omega
  split at run
  next hit =>
    obtain ⟨j,_,hj⟩ := (p (x%16+1) (by omega)).mp (by simpa using hit)
    have miss := safeQ r (i+1) j
    rw [run,At,show (x+1)/16=x/16 by omega]
    exact ⟨i,h,p,by omega,by omega⟩
  next free =>
    have take : a (i+1)=a i+↑(x%16+1) := by
      refine take_slot r p (by omega) (by omega) ?_ ?_
      · simpa using free
      intro j _
      rw [update]
      exact no j
    obtain ⟨e,edge,new⟩ := run
    have next := p.next (by omega) take
    rw [← new] at next
    have t : a (i+1)<a (i+1+1) := r.inc (by omega)
    exact ⟨i+1,h.step take edge,next,by omega,by omega⟩

end Board

end Greedy.Mixed.Exact

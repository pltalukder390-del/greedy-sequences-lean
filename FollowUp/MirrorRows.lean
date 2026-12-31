module

public import FollowUp.MirrorLaw

/-!
# The transient and eventual rows when p = 2q ≥ 20
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- A coordinate need not be normalized. -/
def loc (q i t : ℤ) := i*(4*q+1)+t

/-- The nine rows of the exact support, including the transient. -/
inductive Row (q i t : ℤ) : Prop where
  | a (hi : 0 ≤ i ∧ i ≤ q) (ht : 1 ≤ t ∧ t ≤ 2*q+1)
  | b (hi : i = q+1) (ht : (2 ≤ t ∧ t ≤ q) ∨ (q+3 ≤ t ∧ t ≤ 2*q+2) ∨
      (3*q+2-q%2 ≤ t ∧ t ≤ 3*q+3))
  | c (hi : i = q+2) (ht : (2+q%2 ≤ t ∧ t ≤ q) ∨ (q+3 ≤ t ∧ t ≤ 2*q+2+q%2))
  | d (hi : i = q+3) (ht : (3+q%2 ≤ t ∧ t ≤ q) ∨ (q+2 ≤ t ∧ t ≤ 2*q+3+q%2) ∨ t = 3*q+1)
  | e (hi : i = q+4) (ht : (4+q%2 ≤ t ∧ t ≤ q) ∨ (q+2 ≤ t ∧ t ≤ 2*q+4+q%2) ∨ t = 3*q+2)
  | f (hi : q+5 ≤ i ∧ i ≤ 2*q) (ht : (5+q%2 ≤ t ∧ t ≤ q) ∨
      (q+2 ≤ t ∧ t ≤ 2*q+5+q%2) ∨ (3*q+1 ≤ t ∧ t ≤ 3*q+2))
  | g (hi : i = 2*q+1) (ht : (5+q%2 ≤ t ∧ t ≤ q) ∨
      (q+2 ≤ t ∧ t ≤ 2*q+5+q%2) ∨ t = 3*q+1)
  | h (hi : i = 2*q+2) (ht : (6+q%2 ≤ t ∧ t ≤ q) ∨
      (q+2 ≤ t ∧ t ≤ 2*q+6+q%2) ∨ t = 3*q+2)
  | k (hi : 2*q+3 ≤ i) (ht : (7+q%2 ≤ t ∧ t ≤ q) ∨
      (q+2 ≤ t ∧ t ≤ 2*q+7+q%2) ∨ (3*q+1 ≤ t ∧ t ≤ 3*q+2))

def grid (q x : ℤ) : Prop := ∃ i t, Row q i t ∧ x = loc q i t

def Jump (q i t d : ℤ) : Prop := Edge (grid q) (loc q i t) (loc q i (t+d))

def Good (q i t d : ℤ) : Prop :=
  Step (2*q) (grid q) (loc q i t) (loc q i (t+d)) ∧ d ≤ 2*q+2

variable {q i t j u d : ℤ}

theorem Row.mem (r : Row q i t) : grid q (loc q i t) := ⟨i,t,r,rfl⟩

theorem Row.bounds (r : Row q i t) (hq : 10 ≤ q) :
    0 ≤ i ∧ 1 ≤ t ∧ t ≤ 3*q+3 := by
  cases r <;> omega

theorem roll (q i t k : ℤ) : loc q i t = loc q (i+k) (t-k*(4*q+1)) := by
  unfold loc
  ring

theorem loc_mono (h : i < j) (hq : 10 ≤ q) (ht : t < 4*q+1) (hu : 0 ≤ u) :
    loc q i t < loc q j u := by
  have m := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega)
    (show 0 ≤ 4*q+1 by omega)
  rw [add_mul,one_mul] at m
  unfold loc
  omega

theorem normalized (hq : 10 ≤ q) (ht : 0 ≤ t ∧ t < 4*q+1) :
    grid q (loc q i t) ↔ Row q i t := by
  refine ⟨?_, Row.mem⟩
  rintro ⟨j,u,r,e⟩
  have hu := r.bounds hq
  rcases lt_trichotomy i j with low|rfl|high
  · exact False.elim ((loc_mono low hq ht.2 (by omega : 0 ≤ u)).ne e)
  · rw [show t = u from add_left_cancel e]
    exact r
  · exact False.elim ((loc_mono high hq (by omega : u < 4*q+1) ht.1).ne e.symm)

theorem outside (hq : 10 ≤ q) (k : ℤ) (ht : 0 ≤ t-k*(4*q+1) ∧ t-k*(4*q+1) < 4*q+1)
    (no : ¬Row q (i+k) (t-k*(4*q+1))) : ¬grid q (loc q i t) := by
  rw [roll q i t k,normalized hq ht]
  exact no

theorem across (k : ℤ) (r : Row q (i+k) (t-k*(4*q+1))) : grid q (loc q i t) := by
  rw [roll q i t k]
  exact r.mem

theorem jump (hq : 10 ≤ q) (a : Row q i t) (b : grid q (loc q i (t+d)))
    (hd : 0 < d ∧ d ≤ 2*q+2)
    (same : ∀ u, t < u → u < t+d → ¬ Row q i u)
    (next : ∀ u, t < u → u < t+d → ¬ Row q (i+1) (u-(4*q+1))) :
    Jump q i t d := by
  have := a.bounds hq
  refine ⟨a.mem,b,by unfold loc; omega,?_⟩
  intro z hz hy
  let u := z-i*(4*q+1)
  have hu : t < u ∧ u < t+d := by unfold loc at *; dsimp [u]; omega
  rw [show z = loc q i u by unfold loc; dsimp [u]; omega]
  by_cases lo : u < 4*q+1
  · exact (normalized hq (by omega : 0 ≤ u ∧ u < 4*q+1)).not.mpr (same _ hu.1 hu.2)
  apply outside hq 1 (by omega)
  simpa only [one_mul] using next _ hu.1 hu.2

end Greedy.Mirror

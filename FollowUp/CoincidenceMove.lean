module

public import FollowUp.CoincidenceHead

/-!
# Forcing a finite prefix of a backward rule from its earlier terms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- A transition of the increasing enumeration. -/
def Move (a : ℕ → ℤ) (x d : ℤ) := ∃ i, a i = x ∧ a (i+1) = x+d

variable {h : ℕ} {hh : 0 < h} {a : ℕ → ℤ} {x d z c : ℤ} {F : Form} {hc : 0 < c}

theorem Move.start (m : Move a x d) : Occurs a x := by
  obtain ⟨i,r,_⟩ := m
  exact ⟨_,r⟩

theorem Move.finish (m : Move a x d) : Occurs a (x+d) := by
  obtain ⟨i,_,r⟩ := m
  exact ⟨_,r⟩

theorem Move.omit (m : Move a x d) (inc : StrictMono a) (l : x < z) (r : z < x+d) :
    ¬Occurs a z := by
  obtain ⟨i,e,f⟩ := m
  rintro ⟨j,rfl⟩
  have := inc.lt_iff_lt.mp (show a i < a j by omega)
  have := inc.lt_iff_lt.mp (show a j < a (i+1) by omega)
  omega

theorem Move.incompatible (m : Move a x 1) (r : Several.Run F (back c hc) a) :
    ¬Occurs a (x-c) := by
  obtain ⟨i,e,f⟩ := m
  rintro ⟨j,hj⟩
  have no := r.swap.avoids (show 0 < (1 : ℕ) by omega) i j
  rw [back_value,e,f,show x+1-x=1 by omega,mul_one] at no
  exact no hj.symm

theorem first_block (s : (Target h hh).Run a) (lo : 0 < z) (hi : z ≤ (h : ℤ)+1) :
    Occurs a z := by
  refine ⟨(z-1).toNat,?_⟩
  rw [initial s (by omega)]
  omega

theorem nonpos (s : (Target h hh).Run a) (neg : z ≤ 0) : ¬Occurs a z := by
  rintro ⟨i,rfl⟩
  have := s.pos i
  omega

theorem move (s : (Target h hh).Run a) (hx : Occurs a x) (hd : 0 < d)
    (ready : ¬Occurs a (x-(h : ℤ)*d))
    (blocks : ∀ k : ℤ, 0 < k → k < d → Occurs a (x-(h : ℤ)*k)) : Move a x d := by
  obtain ⟨i,rfl⟩ := hx
  have lo := s.inc (show i < i+1 by omega)
  have hi : a (i+1) ≤ a i+d := by
    apply back_legal s (by omega)
    intro j e
    rw [show a i+d-a i = d by omega] at e
    exact ready ⟨_,e.symm⟩
  refine ⟨i,rfl,?_⟩
  by_contra! bad
  obtain ⟨j,e⟩ := blocks (a (i+1)-a i) (by omega) (by omega)
  apply s.avoids i j
  rw [back_value,e]

theorem one_move (s : (Target h hh).Run a) (hx : Occurs a x)
    (miss : ¬ Occurs a (x-h)) : Move a x 1 := by
  apply move s hx (by omega) _ (by intros; omega)
  rwa [mul_one]

theorem two_move (s : (Target h hh).Run a) (hx : Occurs a x)
    (b : Occurs a (x-h)) (miss : ¬ Occurs a (x-(h : ℤ)*2)) : Move a x 2 := by
  apply move s hx (by omega) miss
  intro k l r
  rwa [show k = 1 by omega,mul_one]

theorem three_move (s : (Target h hh).Run a) (hx : Occurs a x)
    (b : Occurs a (x-h)) (c : Occurs a (x-(h : ℤ)*2))
    (miss : ¬ Occurs a (x-(h : ℤ)*3)) : Move a x 3 := by
  apply move s hx (by omega) miss
  intro k l r
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · rwa [mul_one]
  exact c

theorem four_move (s : (Target h hh).Run a) (hx : Occurs a x)
    (b : Occurs a (x-h)) (c : Occurs a (x-(h : ℤ)*2)) (f : Occurs a (x-(h : ℤ)*3))
    (miss : ¬ Occurs a (x-(h : ℤ)*4)) : Move a x 4 := by
  apply move s hx (by omega) miss
  intro k l r
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · rwa [mul_one]
  · exact c
  exact f

end Greedy.Coincidence

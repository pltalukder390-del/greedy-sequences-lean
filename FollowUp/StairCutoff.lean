module

public import FollowUp.StairFirst
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# An explicit search limit for the first large gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def stateCount (R : ℕ) := (R+1)*2^(2*R+1)

def cutoff (s d c B : ℕ) :=
  s ^ stateCount (radius d c B) + radius d c B

theorem count_eq (R : ℕ) : Fintype.card (State R) = stateCount R := by
  simp [State,stateCount]

variable {s d c B X p i : ℕ} {a b : ℕ → ℕ}

noncomputable def seen (f : ℕ → State p) (n : ℕ) : ℕ := by
  classical
  exact ((range (n+1)).image f).card

theorem Run.new_bound (h : Run s d c b a) (z : Zone a B X) (p : ℕ)
    (e : New (key a (radius d c B)) p) (l : p+radius d c B ≤ X) :
    p < s^seen (key a (radius d c B)) p := by
  classical
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp : p=0
    · rw [hp]; exact pow_pos h.toShape.pos _
    have ps := h.toShape.pos
    have lt := Nat.div_lt_self (show 0 < p by omega) h.size
    have near := ih (p/s) lt (h.parent_new z e l) (by omega)
    have up : p < s^(seen (key a (radius d c B)) (p/s)+1) := by
      rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul ps).mp near
    exact up.trans_le (Nat.pow_le_pow_right ps (show
      seen (key a (radius d c B)) (p/s) < seen (key a (radius d c B)) p by
        unfold seen
        exact image_growth e lt))

theorem Run.locate_first (h : Run s d c b a) (g : FirstLarge a B i) :
    i < cutoff s d c B := by
  classical
  let R := radius d c B
  have t := start_le h.inc i
  unfold cutoff
  by_cases l : a i+B < R
  · unfold R at l; omega
  let p := a i+B-R
  have e : p+R=a i+B := by unfold p; omega
  have r : B ≤ R := by
    have := Nat.le_mul_of_pos_left B (show 0 < d+1 by omega)
    unfold R radius
    omega
  have z := h.new_bound (g.zone h.inc) p (g.new h.inc r e) e.le
  have card : seen (key a R) p ≤ stateCount R := by
    rw [← count_eq]
    unfold seen
    exact card_le_univ _
  have y := z.trans_le (Nat.pow_le_pow_right h.toShape.pos card)
  change i < s ^ stateCount R + R
  omega

end Greedy.Stair

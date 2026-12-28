module

public import Conjectures.Jump.Turn

/-!
# One expanding jump

From x+19 the trial at gap g is x+15-3g. As g runs from 1 to 12m-4
these values run down the entire occupied progression from x+12 to y.
At g=12m-3 the output y-3 is in the preceding jump. All old outputs
are below the candidate. The new view has precisely the required form.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

variable {a : ℕ → ℤ} {i : ℕ} {y m : ℤ}

theorem Stripe.closed (s : Stripe a i y m (12*m-9)) (h : form.Run a) :
    Start a (i+13) (y+48*m-11) (4*m-1) := by
  let x := y+36*m-27
  let t := y+48*m-11
  have hx : x = y+36*m-27 := rfl
  have ht : t = y+48*m-11 := rfl
  have hm := s.size
  have hy := s.high
  have w : BeforeJump a (i+12) x := s.turn.finish h
  have cover (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ 12*m-5) : Occurs a (y+3*j) := by
    by_cases he : j ≤ 12*m-9
    · exact s.full _ lo he
    rcases (show j = 12*m-8 ∨ j = 12*m-7 ∨ j = 12*m-6 ∨ j = 12*m-5 by omega)
        with h3|h6|h9|h12
    · rw [show y+3*j = x+3 by omega]; exact w.plus3
    · rw [show y+3*j = x+6 by omega]; exact w.plus6
    · rw [show y+3*j = x+9 by omega]; exact w.plus9
    · rw [show y+3*j = x+12 by omega]; exact w.plus12
  obtain ⟨u,_⟩ := w.view.step h t (y-3)
    (by omega) (by omega) (by omega) (by omega) (.inr s.back) (by
      intro z hz hz'
      right; right
      rw [show y-3+3*(t-z) = y+3*(t-z-1) by omega]
      exact cover _ (by omega) (by omega))
  refine ⟨by omega,by omega,?_⟩
  apply u.transfer
  all_goals intros; omega

/-- The induction step. The next large gap equals four times the old
one minus three. The number of intervening term increments is 24m-4. -/
theorem Start.next (s : Start a i y m) (h : form.Run a) :
    Start a (i+(24*m-4).toNat) (y+48*m-11) (4*m-1) := by
  have := s.size
  have st := (s.stripe h).closed h
  rwa [show i+9+2*(12*m-13).toNat+13 = i+(24*m-4).toNat by omega] at st

end Greedy.Jump

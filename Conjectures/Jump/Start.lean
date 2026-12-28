module

public import Conjectures.Jump.State

/-!
# First nine moves after a jump of size 3m

Starting at y, take offsets 1,2,3,5,6,8,9,11,12. There can be just three
future obstructions. The first, at y+36m-25, will terminate the long
alternating part. The other two fall in its skipped residue class.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

structure Start (a : ℕ → ℤ) (i : ℕ) (y m : ℤ) : Prop where
  size : 5 ≤ m
  high : y ≤ 18*m-22
  view : View a i (y-3*m-7) (y-3*m-4) (y-3*m-2) (y-3*m-1) (y-3*m) y (· ≤ y)

def pending (y m t r : ℤ) : Prop :=
  r ≤ y+3*t ∨ r = y+36*m-25 ∨ r = y+6*m-8 ∨ r = y+13

structure Stripe (a : ℕ → ℤ) (i : ℕ) (y m t : ℤ) : Prop where
  size : 5 ≤ m
  high : y ≤ 18*m-22
  lo : 4 ≤ t
  hi : t ≤ 12*m-9
  view : View a i (y+3*t-7) (y+3*t-6) (y+3*t-4) (y+3*t-3) (y+3*t-1) (y+3*t)
    (pending y m t)
  stop : ¬ Occurs a (y+36*m-25)
  back : ¬ Occurs a (y-3)
  full : ∀ j : ℤ, 0 ≤ j → j ≤ t → Occurs a (y+3*j)
  empty : ∀ j : ℤ, 1 ≤ j → j < t → ¬ Occurs a (y+3*j+1)

variable {a : ℕ → ℤ} {i : ℕ} {y m : ℤ}

theorem Start.opening (s : Start a i y m) (h : form.Run a) :
    Stripe a (i+9) y m 4 := by
  have h1 := s.size
  have h2 := s.high
  have w := s.view
  obtain ⟨w1,stop⟩ := w.step h (y+1) (y+36*m-25)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w2,_⟩ := w1.step h (y+2) (y+6*m-8)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w3,_⟩ := w2.step h (y+3) (y+7-18*m)
    (by omega) (by omega) (by omega) (by omega) (.inr (nonpositive h (by omega)))
    (by intros; omega)
  obtain ⟨w5,_⟩ := w3.step h (y+5) (y-1)
    (by omega) (by omega) (by omega) (by omega) (.inr (w.hole h (by omega))) (by
      intro z hz hz'
      right; right
      rw [show y-1+3*(y+5-z) = y+2 by omega]
      exact w2.present)
  obtain ⟨w6,_⟩ := w5.step h (y+6) (y+22-18*m)
    (by omega) (by omega) (by omega) (by omega) (.inr (nonpositive h (by omega)))
    (by intros; omega)
  obtain ⟨w8,_⟩ := w6.step h (y+8) (y+4)
    (by omega) (by omega) (by omega) (by omega) (.inr (w5.hole h (by omega)))
    (by intro z hz hz'; right; left; omega)
  obtain ⟨w9,_⟩ := w8.step h (y+9) (y+13)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w11,_⟩ := w9.step h (y+11) (y+7)
    (by omega) (by omega) (by omega) (by omega) (.inr (w8.hole h (by omega)))
    (by intro z hz hz'; right; left; omega)
  obtain ⟨w12,_⟩ := w11.step h (y+12) (y+10)
    (by omega) (by omega) (by omega) (by omega) (.inr (w11.hole h (by omega)))
    (by intros; omega)
  refine ⟨h1,h2,by decide,by omega,?_,stop,w.hole h (by omega),?_,?_⟩
  · apply w12.transfer
    all_goals first | omega | (unfold pending; intros; omega)
  · intro j hj hj'
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl
    · simpa using w.present
    · exact w3.present
    · exact w6.present
    · exact w9.present
    · exact w12.present
  · intro j hj hj'
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
    · exact w5.hole h (by omega)
    · exact w8.hole h (by omega)
    · exact w11.hole h (by omega)

end Greedy.Jump

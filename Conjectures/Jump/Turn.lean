module

public import Conjectures.Jump.Stripe

/-!
# The twelve offsets at the end of the stripe

Let x=y+36m-27. At x the candidate x+2 hits the output of the first
move after y. The other two exceptional old outputs are now behind x.
Offsets 14 and 16, produced during this turn, cause two more rejections.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

structure Turn (a : ℕ → ℤ) (i : ℕ) (x : ℤ) : Prop where
  view : View a i (x-7) (x-6) (x-4) (x-3) (x-1) x (fun r => r ≤ x ∨ r = x+2)
  stop : ¬ Occurs a (x+2)
  missing5 : ¬ Occurs a (x-5)
  missing14 : ¬ Occurs a (x-14)

structure BeforeJump (a : ℕ → ℤ) (i : ℕ) (x : ℤ) : Prop where
  view : View a i (x+11) (x+12) (x+15) (x+17) (x+18) (x+19) (· ≤ x+32)
  plus3 : Occurs a (x+3)
  plus6 : Occurs a (x+6)
  plus9 : Occurs a (x+9)
  plus12 : Occurs a (x+12)

variable {a : ℕ → ℤ} {i : ℕ} {x y m : ℤ}

theorem Stripe.turn (s : Stripe a i y m (12*m-9)) :
    Turn a i (y+36*m-27) := by
  have hm := s.size
  refine ⟨?_,?_,?_,?_⟩
  · apply s.view.transfer
    all_goals first | omega | (unfold pending; intros; omega)
  · rw [show y+36*m-27+2 = y+36*m-25 by omega]
    exact s.stop
  · rw [show y+36*m-27-5 = y+3*(12*m-11)+1 by omega]
    exact s.empty _ (by omega) (by omega)
  · rw [show y+36*m-27-14 = y+3*(12*m-14)+1 by omega]
    exact s.empty _ (by omega) (by omega)

theorem Turn.finish (s : Turn a i x) (h : form.Run a) : BeforeJump a (i+12) x := by
  obtain ⟨w3,_⟩ := s.view.step h (x+3) (x-5)
    (by omega) (by omega) (by omega) (by omega) (.inr s.missing5) (by
      intro z hz hz'
      by_cases he : z = x+2
      · exact .inl (he ▸ s.stop)
      right; left; omega)
  obtain ⟨w4,h14⟩ := w3.step h (x+4) (x+14)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w5,h7⟩ := w4.step h (x+5) (x+7)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w6,_⟩ := w5.step h (x+6) (x-14)
    (by omega) (by omega) (by omega) (by omega) (.inr s.missing14) (by intros; omega)
  obtain ⟨w8,_⟩ := w6.step h (x+8) (x+2)
    (by omega) (by omega) (by omega) (by omega) (.inr s.stop) (by
      intro z hz hz'
      exact .inl ((show z = x+7 by omega) ▸ h7))
  obtain ⟨w9,_⟩ := w8.step h (x+9) (x+7)
    (by omega) (by omega) (by omega) (by omega) (.inr h7) (by intros; omega)
  obtain ⟨w11,_⟩ := w9.step h (x+11) (x+7)
    (by omega) (by omega) (by omega) (by omega) (.inr h7)
    (by intro z hz hz'; right; left; omega)
  obtain ⟨w12,h16⟩ := w11.step h (x+12) (x+16)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w15,_⟩ := w12.step h (x+15) (x+7)
    (by omega) (by omega) (by omega) (by omega) (.inr h7) (by
      intro z hz hz'
      by_cases he : z = x+14
      · exact .inl (he ▸ h14)
      right; left; omega)
  obtain ⟨w17,_⟩ := w15.step h (x+17) (x+23)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by
      intro z hz hz'
      exact .inl ((show z = x+16 by omega) ▸ h16))
  obtain ⟨w18,_⟩ := w17.step h (x+18) (x+32)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by intros; omega)
  obtain ⟨w19,_⟩ := w18.step h (x+19) (x+1)
    (by omega) (by omega) (by omega) (by omega) (.inr (w3.hole h (by omega)))
    (by intros; omega)
  refine ⟨?_,w3.present,w6.present,w9.present,w12.present⟩
  apply w19.transfer
  all_goals intros; omega

end Greedy.Jump

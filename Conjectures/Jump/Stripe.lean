module

public import Conjectures.Jump.Start

/-!
# The alternating part

At offset 3t the next two gaps are 2 and 1 until t=12m-9.
Both newly completed outputs lie in holes. The only pending obstruction
in the two selected residue classes is exactly two beyond the endpoint.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

variable {a : ℕ → ℤ} {i : ℕ} {y m t : ℤ}

theorem Stripe.pair (s : Stripe a i y m t) (h : form.Run a) (ht : t < 12*m-9) :
    Stripe a (i+2) y m (t+1) := by
  have lo := s.lo
  have hm := s.size
  have hole : ¬ Occurs a (y+3*t-2) := by
    rw [show y+3*t-2 = y+3*(t-1)+1 by omega]
    exact s.empty _ (by omega) (by omega)
  obtain ⟨w2,_⟩ := s.view.step h (y+3*t+2) (y+3*t-2)
    (by omega) (by omega) (by unfold pending; omega) (by omega) (.inr hole)
    (by intro z hz hz'; right; left; omega)
  obtain ⟨w3,_⟩ := w2.step h (y+3*t+3) (y+3*t+1)
    (by omega) (by omega) (by unfold pending; omega) (by omega) (.inr (w2.hole h (by omega)))
    (by intros; omega)
  refine ⟨hm,s.high,by omega,by omega,?_,s.stop,s.back,?_,?_⟩
  · apply w3.transfer
    all_goals first | omega | (unfold pending; intros; omega)
  · intro j hj hj'
    by_cases he : j ≤ t
    · exact s.full j hj he
    rw [show y+3*j = y+3*t+3 by omega]
    exact w3.present
  · intro j hj hj'
    by_cases he : j < t
    · exact s.empty j hj he
    exact w2.hole h (by omega)

theorem Start.extend (s : Start a i y m) (h : form.Run a)
    (r : ℕ) (hr : (r:ℤ) ≤ 12*m-13) :
    Stripe a (i+9+2*r) y m (4+r) := by
  induction r with
  | zero => simpa using s.opening h
  | succ r ih =>
    have ht := (ih (by omega)).pair h (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_succ,← add_assoc]
    exact ht

theorem Start.stripe (s : Start a i y m) (h : form.Run a) :
    Stripe a (i+9+2*(12*m-13).toNat) y m (12*m-9) := by
  have := s.size
  have he := s.extend h (12*m-13).toNat (by omega)
  rwa [show (4:ℤ)+↑(12*m-13).toNat = 12*m-9 by omega] at he

end Greedy.Jump

module

public import FollowUp.AscentBalance

/-!
# Every staircase with at least four moves escapes from a single start
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h r t I k m L : ℕ} {a b : ℕ → ℕ}

theorem critical_cap (sz : 2 ≤ s) (q : m+1 ≤ critical s d) :
    (s-1)*m ≤ s*d+(s-1) := by
  have v := (critical_iff sz).mp q
  rw [Nat.mul_succ] at v
  omega

theorem four_impossible (sz : 4 ≤ s) (l : L+1 ≤ critical s d) (v : m+1 ≤ critical s d)
    (u : s*(s-1)*d+s^2*(s-2)+s ≤ (s-1)*L+s*m) : False := by
  have x := Nat.mul_le_mul_left (s-1) (critical_cap (by omega) l)
  have y := Nat.mul_le_mul_left s (critical_cap (by omega) v)
  have w := Nat.mul_le_mul_left (s-1) u
  have z : (s-1)*(s*(s-1)*d+s^2*(s-2)+s) ≤
      (s-1)*(s*d+(s-1))+s*(s*d+(s-1)) := by linarith only [x,y,w]
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le sz
  subst s
  rw [show 4+j-1=j+3 by omega,show 4+j-2=j+2 by omega] at z
  ring_nf at z
  omega

theorem Run.four (p : Run s d h b a) (o : a 0 = h) (pos : 0 < h)
    (sz : 4 ≤ s) (top : r < s) (high : b r = d) : ¬Bounded a := by
  intro bd
  obtain ⟨I,t,u⟩ := p.get_lead o pos (by omega) top high bd
  obtain ⟨k,m,y⟩ := u.last_top
  obtain ⟨v,l⟩ := y.bounds u bd
  have f := y.1.balance_bound u
  exact four_impossible sz l v (by omega)

end Greedy.Stair

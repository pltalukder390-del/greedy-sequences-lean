module

public import FollowUp.RateMenus

/-!
# Local loss from making all multiples agree

The larger union costs at most 3h/L of the total mass, and the loss
from passing to the smaller preferred set is at most 2h/L. Both
estimates apply at once to all k between one and h.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

theorem high_total (L h : ℕ) (b : Box) :
    L*(∑ g ∈ b.F, high L h (b.w g)) ≤ L*b.mass + 2*h*b.mass := by
  unfold Box.mass
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  rw [high,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_div_le _ _) _

theorem low_total (L h : ℕ) (b : Box) (F : Finset ℕ) :
    L*(∑ g ∈ F, b.w g) ≤ L*(∑ g ∈ F, low L h (b.w g)) + h*(∑ g ∈ F, b.w g) := by
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  rw [low,Nat.mul_sub]
  have := Nat.mul_div_le (h*b.w g) L
  omega

variable {b : Box} {K L h x W : ℕ}

theorem Smooth.joint_le (s : Smooth b K L) (pl : 0 < L) (lim : h ≤ K) (W x : ℕ) :
    L*(joint b W x h).card ≤ L*b.mass + 3*h*b.mass := by
  have hp := le_trans (card_le_card (s.joint_subset pl lim W x)) (card_union_le _ _)
  have e := le_trans hp (Nat.add_le_add (layer_le _ _ _) (excess_le _ _ _ _))
  apply le_trans (Nat.mul_le_mul_left L e)
  rw [Nat.mul_add,show L*(h*b.bad) = h*(L*b.bad) by ring]
  have a := high_total L h b
  have d := Nat.mul_le_mul_left h s.small
  rw [show 3*h*b.mass = 2*h*b.mass + h*b.mass by ring]
  omega

theorem Smooth.prefer_ge (s : Smooth b K L) (ph : 1 ≤ h)
    (inj : Set.InjOn (index W x) ↑b.F) (U : Finset ℕ) :
    L*b.raw U ≤ L*(prefer b W x L h U).card + 2*h*b.mass := by
  have sub : b.I ∩ U ⊆ b.F := inter_subset_left.trans s.inner
  have he : Set.InjOn (index W x) ↑(b.I ∩ U) := fun _ hg _ hj e => inj (sub hg) (sub hj) e
  rw [prefer,layer_card _ he]
  have a := Nat.mul_le_mul_left L (b.raw_inside U)
  rw [Nat.mul_add] at a
  have p := low_total L h b (b.I ∩ U)
  have q : h*(∑ g ∈ b.I ∩ U, b.w g) ≤ h*b.mass :=
    Nat.mul_le_mul_left h (sum_le_sum_of_subset sub)
  have v : b.mass ≤ h*b.mass := by simpa using Nat.mul_le_mul_right b.mass ph
  have := s.small
  rw [show 2*h*b.mass = 2*(h*b.mass) by ring]
  omega

theorem mass_le_joint (b : Box) (ph : 1 ≤ h) (inj : Set.InjOn (index W x) ↑b.F) :
    b.mass ≤ (joint b W x h).card := by
  have e := card_le_card (menu_joint b W x ph)
  rw [menu,layer_card _ inj] at e
  exact e

theorem Smooth.local_score (s : Smooth b K L) (pl : 0 < L) (ph : 1 ≤ h)
    (lim : h ≤ K) (inj : Set.InjOn (index W x) ↑b.F) (U : Finset ℕ) :
    (L*b.raw U - 5*h*b.mass)*(joint b W x h).card ≤
      L*b.mass*(prefer b W x L h U).card :=
  score_bound (mass_le_joint b ph inj) (b.raw_le U) (s.joint_le pl lim W x) (s.prefer_ge ph inj U)

end Greedy.Rates

module

public import FollowUp.AscentLast

/-!
# Cancelling the last index between two neighboring gap bounds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h r t I k m L e : ℕ} {a b : ℕ → ℕ}

theorem balance (sz : 3 ≤ s) (ht : d+e+(s-2) ≤ I) (base : I ≤ k)
    (step : m = (s-1)*(k-I)+(s*(I-d)+r+1))
    (dist : L+(s*(k-d)+r) = s*(I-e)+t) :
    s*(s-1)*d+s*e+s^2*(s-2)+s+(s-1)*t+r ≤ (s-1)*L+s*m := by
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le ht
  let w := k-I
  have f : k-d = w+(e+(s-2)+n) := by unfold w; omega
  have u : I-e = d+(s-2)+n := by omega
  have v : I-d = e+(s-2)+n := by omega
  rw [f,u] at dist
  rw [step,v]
  change _ ≤ (s-1)*L+s*((s-1)*w+(s*(e+(s-2)+n)+r+1))
  have g := congrArg (fun x => (s-1)*x) dist
  have p := Nat.zero_le (s^2*n)
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le sz
  subst s
  rw [show 3+j-1=j+2 by omega,show 3+j-2=j+1 by omega] at g ⊢
  linarith only [p,g]

theorem Climb.balance_bound (v : Climb s b a I r t k m) (u : Lead s d h b a I r t) :
    s*(s-1)*d+s*b t+s^2*(s-2)+s+(s-1)*t+r ≤
      (s-1)*(visit s b I t-visit s b k r)+s*m := by
  apply balance u.size u.height v.base
  · simpa only [visit,u.high] using v.slope
  have l := Nat.sub_add_cancel v.early.le
  simpa only [visit,u.high] using l

end Greedy.Stair

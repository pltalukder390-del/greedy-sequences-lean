module

public import FollowUp.OrderOptimal
public import FollowUp.OrderPair
public import FollowUp.OrderInteger
public import FollowUp.OrderMass

/-!
# Checking a mesh certificate and using it for both greedy models
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

set_option maxHeartbeats 2500000 in
theorem hundred :
    test (exampleForm 16 6 3) 100 23 ∧ ¬ test (exampleForm 16 6 3) 100 22 := by
  constructor <;> decide +kernel

theorem certified_bound {Q F : Form} {n D : ℕ} (fp : Positive F)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 1<Q.last) (h : test Q n D) :
    (∃! a, Q.Run a ∧ PeriodicGaps a) ∧
    (∃! a, Run F Q a) ∧
    ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G := by
  have c := verified (by omega : 0<Q.last) h
  exact ⟨complete unit wide z c,joint fp unit wide z c⟩

end Greedy.Mixed.Ordered

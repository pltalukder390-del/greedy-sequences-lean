module

public import FollowUp.LagReduction
public import FollowUp.LagShort
public import FollowUp.LagWide

/-!
# Reachable states for short and critical lags
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def shortList (e : Bool) (k : ℕ) : Finset Frame :=
  let common := {initial, core false true false false,core false true false true,
    core false false true false,core false false false true}
  let missed := core true e (!e) e
  let s := insert missed common
  if e || decide (k≠1) then insert (core false false false false) s else s

def wideList (t : ℕ) : Finset Frame :=
  let s := {initial,
    core false false false false,
    edge false true false true false false,
    edge false true false true false true,
    edge false true false false true false,
    core false true false true,
    edge false false true false false true,
    edge false false false true false true,
    core false false false true,
    edge true true false true false true}
  if t=2 then insert (edge true true false true false false) s else s

def smallCert (e : Bool) (k b : ℕ) : Prop :=
  let t := k+b+1
  Cert t (shortStep e t k) (shortList e k) (if e || decide (k≠1) then 7 else 6)

def bigCert (t : ℕ) : Prop :=
  Cert t (wideStep t) (wideList t) (if t=2 then 11 else 10)

instance (e : Bool) (k b : ℕ) : Decidable (smallCert e k b) := by
  unfold smallCert
  infer_instance

instance (t : ℕ) : Decidable (bigCert t) := by
  unfold bigCert
  infer_instance

set_option maxHeartbeats 2000000

theorem small_certificates (e : Bool) (k b : ℕ) (lo : 1 ≤ k) (hi : k ≤ 4) (r : b ≤ 4) :
    smallCert e k b := by
  have x : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have y : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases x with rfl|rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl|rfl|rfl <;>
    cases e <;> decide

theorem big_certificates (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ 5) : bigCert t := by
  have w : t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases w with rfl|rfl|rfl|rfl <;> decide

end Greedy.Lag

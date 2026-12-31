module

public import FollowUp.WideResidue

/-!
# Finite checks for the 70,176-state binary machine
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- The small machine needs no distance or history information.
A parent pointer certifies accessibility. Two further indices put the
residues in increasing order without renumbering the graph. -/
structure Compact where
  size : ℕ
  out : ℕ → Bool
  step : ℕ → ℕ → ℕ
  parent : ℕ → ℕ
  digit : ℕ → ℕ
  rank : ℕ → ℕ
  order : ℕ → ℕ
  number : ℕ → ℕ

namespace Compact
variable (S : Compact) (P : Pages) (i : ℕ)

def morph := P.project i<S.size ∧ S.out (P.project i)=(P.table.label i).take ∧
  S.step (P.project i) 0=P.project (P.table.step i 0) ∧
  S.step (P.project i) 1=P.project (P.table.step i 1)
instance : Decidable (S.morph P i) := by unfold morph; infer_instance

def fromBelow := i=0 ∨
  (S.parent i<i ∧ S.digit i<2 ∧ S.step (S.parent i) (S.digit i)=i)
instance : Decidable (S.fromBelow i) := by unfold fromBelow; infer_instance

def sorted (k : ℕ) := S.number (S.order k)

def verify := S.fromBelow i ∧ S.rank i<S.size ∧ S.order (S.rank i)=i ∧
  (i+1<S.size → S.sorted i<S.sorted (i+1)) ∧
  S.number i=blend (S.out i) (S.number (S.step i 0)) (S.number (S.step i 1)) % 2^33
instance : Decidable (S.verify i) := by unfold verify; infer_instance

def morphTest := decide (S.morph P i)
def verifyTest := decide (S.verify i)

structure Valid : Prop where
  start : P.project 0=0
  big : ∀ i<P.m, S.morph P i
  small : ∀ i<S.size, S.verify i

theorem checked (t : P.project 0=0) (u : Holds (S.morphTest P) 0 P.m)
    (v : Holds S.verifyTest 0 S.size) : S.Valid P :=
  ⟨t,fun _ e => of_decide_eq_true (u _ (Nat.zero_le _) e),
    fun _ e => of_decide_eq_true (v _ (Nat.zero_le _) e)⟩

/-- Each page carries 64 records, each with 121 used bits in a 128-bit slot. -/
def unpack (size : ℕ) (f : ℕ → ℕ) : Compact :=
  let atRow (i : ℕ) := f (i/64) >>> (128*(i%64))
  { size
    out := fun i => (atRow i).testBit 0
    step := fun i j => (atRow i >>> (1+17*j))%131072
    parent := fun i => (atRow i >>> 35)%131072
    digit := fun i => (atRow i >>> 52)%2
    rank := fun i => (atRow i >>> 53)%131072
    order := fun i => (atRow i >>> 70)%131072
    number := fun i => (atRow i >>> 87)%8589934592 }

end Compact

end Greedy.DyadicPair

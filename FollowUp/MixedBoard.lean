module

public import FollowUp.MixedPrefix

/-!
# Finite certificates for the interaction of parent and child gaps
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

open Ternary

/-- A gap graph, short blocks of candidate tests, and a relation between
two readings of a path. No assumption of automaticity is used. -/
structure Board where
  start : ℕ
  mask : ℕ → ℕ
  len : ℕ → ℕ
  degree : ℕ → ℕ
  toState : ℕ → ℕ → ℕ
  blocks : ℕ
  code : ℕ → ℕ → ℕ
  size : ℕ
  parent : ℕ → ℕ
  slot : ℕ → ℕ
  next : ℕ → ℕ → ℕ

namespace Board
variable (B : Board)

def Edge (p k q : ℕ) :=
  0<k ∧ k≤9 ∧ B.len q=k ∧ ∃ i<B.degree p, B.toState p i=q
instance (p k q : ℕ) : Decidable (B.Edge p k q) := by unfold Edge; infer_instance

/-- A code is 16 times a path state plus the number of trials since the
last selected integer. Zero is used for the unused ends of short blocks. -/
def Move (x y : ℕ) :=
  0<x ∧ x%16<9 ∧
  if (B.mask (x/16)).testBit (x%16) then y=x+1
  else y%16=0 ∧ B.Edge (x/16) (x%16+1) (y/16) ∧
    B.mask (y/16)=bump (B.mask (x/16)) (x%16+1)
instance (x y : ℕ) : Decidable (B.Move x y) := by unfold Move; infer_instance

def block (n b : ℕ) :=
  ∀ t<n, B.code b (t+1)≠0 → B.Move (B.code b t) (B.code b (t+1))
instance (n b : ℕ) : Decidable (B.block n b) := by unfold block; infer_instance

def node (i : ℕ) := B.code (B.slot i) 0

/-- At a parent sum, advance to the next parent sum. The last trial is
always skipped. Its effect on the code is addition by one. -/
def branch (i j : ℕ) :=
  B.next i j<B.size ∧
  B.parent (B.next i j)=B.toState (B.parent i) j ∧
  B.node (B.next i j)=
    B.code (B.slot i) (B.len (B.parent i)+B.len (B.toState (B.parent i) j)-1)+1
instance (i j : ℕ) : Decidable (B.branch i j) := by unfold branch; infer_instance

def row (i : ℕ) :=
  B.slot i<B.blocks ∧
  1<B.node i ∧ B.node i%16≤9 ∧
  ∀ j<B.degree (B.parent i), B.branch i j
instance (i : ℕ) : Decidable (B.row i) := by unfold row; infer_instance

def init :=
  0<B.size ∧ B.parent 0=B.start ∧ B.len B.start=1 ∧
  B.mask B.start=4 ∧ B.node 0=16*B.start+1
instance : Decidable B.init := by unfold init; infer_instance

def testBlock (n b : ℕ) := decide (B.block n b)
def testRow (i : ℕ) := decide (B.row i)

structure Checked (n : ℕ) : Prop where
  base : B.init
  sweeps : ∀ b<B.blocks, B.block n b
  relation : ∀ i<B.size, B.row i

abbrev Valid := B.Checked 17

theorem checked (n : ℕ) (w : B.init) (s : Holds (B.testBlock n) 0 B.blocks)
    (t : Holds B.testRow 0 B.size) : B.Checked n :=
  ⟨w,fun i b => of_decide_eq_true (p:=B.block n i) (s i (Nat.zero_le _) b),
    fun i b => of_decide_eq_true (p:=B.row i) (t i (Nat.zero_le _) b)⟩

end Board

end Greedy.Mixed.Exact

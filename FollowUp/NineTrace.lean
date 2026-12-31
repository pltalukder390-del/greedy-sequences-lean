module

public import FollowUp.NineRule

/-!
# A sequential record and a ternary consistency equation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- Information at an integer n, immediately before processing it.
An age of zero indicates no previous term. Distances to the right are strict. -/
structure Cell where
  take : Bool
  age : ℕ
  gap : ℕ
  right : ℕ
  jump : ℕ
  past : ℕ
  todo : ℕ
  width : ℕ
  deriving DecidableEq, Repr

namespace Cell
variable (x : Cell) (p : Spec)

/-- Amount by which the tentative signed value lies to the left of n. -/
def back : ℤ := p.d*x.age+p.c*x.gap

def active := x.age≠0 ∧ (p.c=0 ∨ x.gap≠0)
instance : Decidable (x.active p) := by unfold active; infer_instance

def denied := x.todo.testBit 0 ||
  (decide (x.active p) && (decide (x.back p=0) ||
    (decide (0<x.back p) && x.past.testBit ((x.back p).toNat-1))))

def ticket : ℕ :=
  if x.take=true ∧ x.active p ∧ x.back p<0 then 2^((-x.back p).toNat-1) else 0

def start : Prop := x.take=false ∧ x.age=0 ∧ x.gap=0 ∧ x.right=1 ∧ x.past=0 ∧ x.todo=0
instance : Decidable x.start := by unfold start; infer_instance

def ok : Prop := x.age≤p.G ∧ 0<x.right ∧ x.right≤p.G ∧ (x.active p → x.back p≤x.width)
instance : Decidable (x.ok p) := by unfold ok; infer_instance

def ageOut : ℕ := if x.take then 1 else if x.age=0 then 0 else x.age+1
def gapOut := if x.take then x.age else x.gap

/-- Agreement as the cursor advances by one. -/
def link (y : Cell) : Prop :=
  y.age=x.ageOut ∧ (p.prev=true → y.gap=x.gapOut) ∧
  x.right=(if y.take then 1 else 1+y.right) ∧
  (p.pos=.allThree → x.jump=if y.take then y.right else y.jump) ∧
  y.width≤x.width+1 ∧ y.past=Nat.bit x.take x.past % 2^y.width ∧
  y.todo=(x.todo/2 ||| x.ticket p)
instance (y : Cell) : Decidable (x.link p y) := by unfold link; infer_instance

/-- First-rule exclusions among 3n,3n+1,3n+2. The cut lies between n and n+1. -/
def cross (j : ℕ) : Prop :=
  let a := if x.take then 0 else x.age
  let b := x.gapOut
  (x.take=true ∨ x.age≠0) ∧
    match p.pos with
    | .oneTwo => j+a=2*x.right
    | .twoOne => j+2*a=x.right
    | .allThree => (j+a=2*x.right+x.jump) ∨ (b≠0 ∧ j+2*a+b=x.right)

instance (j : ℕ) : Decidable (x.cross p j) := by
  unfold cross
  cases p.pos <;> infer_instance

def predict (j : ℕ) (y : Cell) : Prop :=
  (x.take=false ∧ x.age=0 ∧ j=0) ∨
    (y.take=true ↔ ¬ x.cross p j ∧ y.denied p=false)
instance (j : ℕ) (y : Cell) : Decidable (x.predict p j y) := by unfold predict; infer_instance

end Cell

structure Trace (p : Spec) (s : ℕ → Cell) : Prop where
  start : (s 0).start
  ok : ∀ n, (s n).ok p
  link : ∀ n, (s n).link p (s (n+1))

/-- The base-independent record constraints above are also useful with a
binary dilation. Only the next condition is specific to base three. -/
def Predictions (p : Spec) (s : ℕ → Cell) :=
  ∀ n j, j<3 → (s n).predict p j (s (3*n+j))

end Greedy.Ternary

module

public import FollowUp.WideRule

/-!
# Cell tests specialized to the dyadic pair
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- Untrusted label with the five fields used in this example. -/
structure Label where
  take : Bool
  age : ℕ
  right : ℕ
  history : ℕ
  width : ℕ

namespace Label
variable (x y : Label)

def cell : Cell := ⟨x.take,x.age,0,x.right,0,x.history,0,x.width⟩

def initial := x.take=false ∧ x.age=0 ∧ x.right=1 ∧ x.history=0
instance : Decidable x.initial := by unfold initial; infer_instance

def ok := x.age≤17 ∧ 0<x.right ∧ x.right≤17 ∧ 4*x.age≤x.width
instance : Decidable x.ok := by unfold ok; infer_instance

def link :=
  y.age=(if x.take then 1 else if x.age=0 then 0 else x.age+1) ∧
  x.right=(if y.take then 1 else 1+y.right) ∧
  y.width≤x.width+1 ∧ y.history=(2*x.history+x.take.toNat) % 2^y.width
instance : Decidable (x.link y) := by unfold link; infer_instance

def hit (j : ℕ) := (x.take=true ∨ x.age≠0) ∧
  j+(if x.take then 0 else x.age)=x.right
instance (j : ℕ) : Decidable (x.hit j) := by unfold hit; infer_instance

def predict (j : ℕ) := (x.take=false ∧ x.age=0 ∧ j=0) ∨
  (y.take=true ↔ ¬x.hit j ∧ ¬(y.age≠0 ∧ y.history.testBit (4*y.age-1)=true))
instance (j : ℕ) : Decidable (x.predict y j) := by unfold predict; infer_instance

theorem start (w : x.initial) : x.cell.start :=
  ⟨w.1,w.2.1,rfl,w.2.2.1,w.2.2.2,rfl⟩

theorem bounds (w : x.ok) : x.cell.ok cfg := by
  refine ⟨w.1,w.2.1,w.2.2.1,fun _ => ?_⟩
  have := w.2.2.2
  simp only [Cell.back,cell,cfg]
  omega

theorem agrees (w : x.link y) : x.cell.link cfg y.cell := by
  refine ⟨w.1,by simp [cfg,Spec.prev],w.2.1,by simp [cfg],w.2.2.1,?_,?_⟩
  · have t := w.2.2.2
    cases h : x.take <;> simpa [cell,h,Nat.bit,Nat.two_mul] using t
  have b : ¬x.cell.back cfg<0 := by simp [Cell.back,cell,cfg]
  simp [Cell.ticket,b,show y.cell.todo=0 from rfl,show x.cell.todo=0 from rfl]

theorem allowed : x.cell.denied cfg=false ↔
    ¬(x.age≠0 ∧ x.history.testBit (4*x.age-1)=true) := by
  have back : x.cell.back cfg=↑(4*x.age) := by simp [Cell.back,cell,cfg]
  unfold Cell.denied
  rw [back]
  by_cases z : x.age=0
  · simp [Cell.active,cell,z]
  have pos : 0<(↑(4*x.age):ℤ) := by omega
  simp only [decide_eq_true pos,decide_eq_false pos.ne',Int.toNat_natCast]
  simp [Cell.active,cell,cfg,z]

end Label

end Greedy.DyadicPair

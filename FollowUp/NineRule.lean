module

public import FollowUp.Model
public import FollowUp.LagMinimal

/-!
# The nine pairs in Thanh, Volume 2, Conjecture 7.10
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- The three positive rules of sum three. -/
inductive Kind where
  | oneTwo | twoOne | allThree
  deriving DecidableEq, Repr

/-- Prefix sums c,d of the signed rule. If c vanishes, use the two-term rule
(d,1-d), starting at the second term. Otherwise use (c,d-c,1-d). -/
structure Spec where
  pos : Kind
  c : ℤ
  d : ℤ
  G : ℕ
  last : d ≠ 1

def three (x y z : ℤ) (hz : z≠0) : Form where
  d := 2
  c i := if i=0 then x else y
  last := z
  last_ne := hz

def two (x y : ℤ) (hy : y≠0) : Form where
  d := 1
  c _ := x
  last := y
  last_ne := hy

namespace Spec
variable (p : Spec)

def first : Form :=
  match p.pos with
  | .oneTwo => two 1 2 (by decide)
  | .twoOne => two 2 1 (by decide)
  | .allThree => three 1 1 1 (by decide)

def second : Form :=
  if p.c=0 then two p.d (1-p.d) (by have := p.last; omega)
  else three p.c (p.d-p.c) (1-p.d) (by have := p.last; omega)

def prev : Bool := decide (p.c≠0 ∨ p.pos=.allThree)

end Spec

def rule1 : Spec := ⟨.oneTwo,0,-2,6,by decide⟩
def rule2 : Spec := ⟨.twoOne,0,4,17,by decide⟩
def rule3 : Spec := ⟨.twoOne,3,-1,5,by decide⟩
def rule4 : Spec := ⟨.twoOne,-1,0,5,by decide⟩
def rule5 : Spec := ⟨.oneTwo,2,-2,6,by decide⟩
def rule6 : Spec := ⟨.twoOne,2,-2,6,by decide⟩
def rule7 : Spec := ⟨.twoOne,1,3,11,by decide⟩
def rule8 : Spec := ⟨.twoOne,2,2,8,by decide⟩
def rule9 : Spec := ⟨.allThree,0,3,8,by decide⟩

def rules : List Spec := [rule1,rule2,rule3,rule4,rule5,rule6,rule7,rule8,rule9]

def Conjecture (p : Spec) : Prop :=
  (∃! a, Run p.first p.second a) ∧
  ∀ a, Run p.first p.second a →
    Automatic 3 (fun n => Occurs a n) ∧
    (∀ i, a (i+1)-a i ≤ p.G) ∧ ∃ i, a (i+1)-a i=p.G

theorem trial2 {u v : ℤ} {hv : v≠0} (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    (two u v hv).trial a k x = u * a k + v*x := by simp [Form.trial,two]

theorem trial3 {u v w : ℤ} {hw : w≠0} (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    (three u v w hw).trial a k x = u*a k+v*a (k+1)+w*x := by
  simp [Form.trial,three,Finset.sum_range_succ]

end Greedy.Ternary

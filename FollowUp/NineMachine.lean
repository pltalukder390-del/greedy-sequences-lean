module

public import FollowUp.NineRun

/-!
# A finite certificate using states and adjacent state pairs
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- All indices are natural numbers. Only records below the stated sizes are read
after the range checks. A back pointer witnesses reachability of a noninitial
state. The other pointers certify membership of an ordered pair in the edge set. -/
structure Machine where
  size : ℕ
  count : ℕ
  cell : ℕ → Cell
  step : ℕ → ℕ → ℕ
  parent : ℕ → ℕ
  digit : ℕ → ℕ
  inner : ℕ → ℕ → ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  outer : ℕ → ℕ

namespace Machine
variable (M : Machine) (p : Spec) (i j : ℕ)

def names (e x y : ℕ) := e<M.count ∧ M.left e=x ∧ M.right e=y
instance (e x y : ℕ) : Decidable (M.names e x y) := by unfold names; infer_instance

def sibling := M.names (M.inner i j) (M.step i j) (M.step i (j+1))
instance : Decidable (M.sibling i j) := by unfold sibling; infer_instance

def branch := M.step i j<M.size ∧ (M.cell i).predict p j (M.cell (M.step i j))
instance : Decidable (M.branch p i j) := by unfold branch; infer_instance

def fromEarlier :=
  i=0 ∨ (M.parent i<i ∧ M.digit i<3 ∧ M.step (M.parent i) (M.digit i)=i)
instance : Decidable (M.fromEarlier i) := by unfold fromEarlier; infer_instance

def vertex := (M.cell i).ok p ∧ M.fromEarlier i ∧
  M.branch p i 0 ∧ M.branch p i 1 ∧ M.branch p i 2 ∧ M.sibling i 0 ∧ M.sibling i 1
instance : Decidable (M.vertex p i) := by unfold vertex; infer_instance

def edge := M.left i<M.size ∧ M.right i<M.size ∧
  (M.cell (M.left i)).link p (M.cell (M.right i)) ∧
  M.names (M.outer i) (M.step (M.left i) 2) (M.step (M.right i) 0)
instance : Decidable (M.edge p i) := by unfold edge; infer_instance

def init := 0<M.size ∧ M.step 0 0=0 ∧ (M.cell 0).start ∧
  i<M.size ∧ (M.cell i).take=true ∧ (M.cell i).right=p.G
instance : Decidable (M.init p i) := by unfold init; infer_instance

structure Valid : Prop where
  root : ∃ i, M.init p i
  vertices : ∀ i<M.size, M.vertex p i
  edges : ∀ i<M.count, M.edge p i

/-- Read a base-three expansion from the most significant end. -/
def state (n : ℕ) : ℕ :=
  if h : n=0 then 0 else M.step (state (n/3)) (n%3)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def stream (n : ℕ) := M.cell (M.state n)
def Adj (x y : ℕ) := ∃ e, M.names e x y

theorem state_zero : M.state 0=0 := by rw [state,dite_eq_left rfl]

namespace Valid
variable {M : Machine} {p : Spec} {i j n : ℕ}

theorem read (v : M.Valid p) (n : ℕ) (w : j<3) :
    M.state (3*n+j)=M.step (M.state n) j := by
  rw [state]
  split
  next e =>
    obtain ⟨_,_,t,_⟩ := v.root
    rw [show n=0 by omega,show j=0 by omega,M.state_zero,t]
  next =>
    rw [show (3*n+j)/3=n by omega,show (3*n+j)%3=j by omega]

theorem branch_at (v : M.Valid p) (l : i<M.size) (w : j<3) : M.branch p i j := by
  obtain ⟨_,_,a,b,c,_⟩ := v.vertices i l
  interval_cases j <;> assumption

theorem inside (v : M.Valid p) (n : ℕ) : M.state n < M.size := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|l
    · rw [M.state_zero]
      exact v.root.choose_spec.1
    have u := Nat.div_lt_self l (by decide : 1<3)
    have e := v.read (n/3) (Nat.mod_lt n (by decide : 0<3))
    rw [Nat.div_add_mod] at e
    rw [e]
    exact (v.branch_at (ih _ u) (Nat.mod_lt _ (by decide))).1

theorem reaches (v : M.Valid p) (l : i<M.size) : ∃ n, M.state n=i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases (v.vertices i l).2.1 with rfl|⟨a,b,c⟩
    · exact ⟨0,M.state_zero⟩
    obtain ⟨n,e⟩ := ih _ a (lt_trans a l)
    exact ⟨3*n+M.digit i,by rw [v.read n b,e,c]⟩

end Valid
end Machine

end Greedy.Ternary

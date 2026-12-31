module

public import FollowUp.WideCell

/-!
# Packed dyadic graph and local checks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- Each state and edge is indexed by a natural number. The certificate
contains a pointer to a sibling edge and to each required boundary edge. -/
structure Table where
  m : ℕ
  e : ℕ
  label : ℕ → Label
  step : ℕ → ℕ → ℕ
  sibling : ℕ → ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  boundary : ℕ → ℕ

namespace Table
variable (D : Table) (i j : ℕ)

def names (u v : ℕ) := i<D.e ∧ D.left i=u ∧ D.right i=v
instance (u v : ℕ) : Decidable (D.names i u v) := by unfold names; infer_instance

def moves := D.step i j<D.m ∧ (D.label i).predict (D.label (D.step i j)) j
instance : Decidable (D.moves i j) := by unfold moves; infer_instance

def row := (D.label i).ok ∧ D.moves i 0 ∧ D.moves i 1 ∧
  D.names (D.sibling i) (D.step i 0) (D.step i 1)
instance : Decidable (D.row i) := by unfold row; infer_instance

def edge := D.left i<D.m ∧ D.right i<D.m ∧ (D.label (D.left i)).link (D.label (D.right i)) ∧
  D.names (D.boundary i) (D.step (D.left i) 1) (D.step (D.right i) 0)
instance : Decidable (D.edge i) := by unfold edge; infer_instance

def rowTest := decide (D.row i)
def edgeTest := decide (D.edge i)

def init := 0<D.m ∧ D.step 0 0=0 ∧ (D.label 0).initial
instance : Decidable D.init := by unfold init; infer_instance

structure Valid : Prop where
  start : D.init
  rows : ∀ i<D.m, D.row i
  edges : ∀ i<D.e, D.edge i

theorem checked (w : D.init) (r : Holds D.rowTest 0 D.m) (a : Holds D.edgeTest 0 D.e) :
    D.Valid :=
  ⟨w,fun _ h => of_decide_eq_true (r _ (Nat.zero_le _) h),
    fun _ h => of_decide_eq_true (a _ (Nat.zero_le _) h)⟩

end Table

/-- Pages are indexed by closed binary decision trees. -/
def splitAt (cut : ℕ) (l r : ℕ → ℕ) (i : ℕ) := if i<cut then l i else r i
def leaf (data : ℕ) (_ : ℕ) := data

structure Pages where
  m : ℕ
  e : ℕ
  rows : ℕ → ℕ
  pairs : ℕ → ℕ

namespace Pages
variable (P : Pages)

def word (i : ℕ) := P.rows (i/64) >>> (160*(i%64))
def pair (i : ℕ) := P.pairs (i/128) >>> (54*(i%128))
def decode (w : ℕ) : Label :=
  ⟨w.testBit 0,(w >>> 1)%32,(w >>> 6)%32,(w >>> 18)%295147905179352825856,
    (w >>> 11)%128⟩

def table : Table where
  m := P.m
  e := P.e
  label i := decode (P.word i)
  step i j := (P.word i >>> (86+18*j))%262144
  sibling i := (P.word i >>> 122)%262144
  left i := P.pair i %262144
  right i := (P.pair i >>> 18)%262144
  boundary i := (P.pair i >>> 36)%262144

def project (i : ℕ) := (P.word i >>> 140)%131072

end Pages

end Greedy.DyadicPair

module

public import FollowUp.WideLower

/-!
# A 26-periodic component and paths of length at most sixteen
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- The 26 phases lead to 14 states. Phases 10 and 23 have equal
children and distinct outputs. Most shifts by 13 coincide already. -/
def phase (i : ℕ) :=
  (0x603430191eac0c05c4dd8301613750c0543ace1d660eb2875903ac6301a180c8c060602e26ec180b09ba8602a1d670eb3075943ac81d63
    >>> (17*(i%26)))%131072

/-- The periodic word starting with 0010010001111. -/
def pattern (i : ℕ) := (0x3449e24 : ℕ).testBit (i%26)

namespace Compact
variable (S : Compact) (i : ℕ)

def cycles := S.out (phase i)=pattern i ∧ S.step (phase i) 0=phase (2*i) ∧
  S.step (phase i) 1=phase (2*i+1)
instance : Decidable (S.cycles i) := by unfold cycles; infer_instance
def cycleTest := decide (S.cycles i)

end Compact

structure Routes where
  words : ℕ → ℕ

namespace Routes
variable (R : Routes) (S : Compact) (i : ℕ)

def info := R.words (i/512) >>> (11*(i%512))
def dist := (R.info i >>> 6)%32
def index := (R.info i >>> 1)%32
def digit := R.info i%2

def route := R.dist i≤16 ∧ (R.dist i=0 → i=phase (R.index i)) ∧
  R.dist (S.step i (R.digit i))≤R.dist i-1
instance : Decidable (R.route S i) := by unfold route; infer_instance
def test := decide (R.route S i)

structure Valid : Prop where
  steps : ∀ i<26, S.cycles i
  paths : ∀ i<S.size, R.route S i

theorem checked (u : Holds S.cycleTest 0 26) (v : Holds (R.test S) 0 S.size) :
    R.Valid S := ⟨fun _ b => of_decide_eq_true (u _ (Nat.zero_le _) b),
      fun _ b => of_decide_eq_true (v _ (Nat.zero_le _) b)⟩

end Routes

end Greedy.DyadicPair

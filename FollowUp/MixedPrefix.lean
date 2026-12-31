module

public import FollowUp.MixedMask
public import FollowUp.NineScan

/-!
# A linear prefix certificate for an attained gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

open Ternary

/-- At row i, cut i is the number of old pair sums strictly below
the proposed term with index i+1. The certificate also records the
pending mask immediately after each selected term. -/
structure PrefixData where
  term : ℕ → ℕ
  mask : ℕ → ℕ
  cut : ℕ → ℕ

namespace PrefixData
variable (D : PrefixData) (i : ℕ)

def plus (j : ℕ) := D.term j + D.term (j+1)
def dist := D.term (i+1) - D.term i

def hole (t : ℕ) :=
  (D.mask i).testBit t = true ∨
  ∃ b<D.dist i, b<D.cut i ∧ D.plus (D.cut i-1-b) = D.term i+(t+1)
instance (t : ℕ) : Decidable (D.hole i t) := by unfold hole; infer_instance

def line :=
  D.term i < D.term (i+1) ∧
  D.cut i ≤ i ∧
  (0 < D.cut i → D.plus (D.cut i-1) < D.term (i+1)) ∧
  (D.cut i < i → D.term (i+1) < D.plus (D.cut i)) ∧
  (D.mask i).testBit (D.dist i-1) = false ∧
  D.mask (i+1) = bump (D.mask i) (D.dist i) ∧
  ∀ t<D.dist i-1, D.hole i t
instance : Decidable (D.line i) := by unfold line; infer_instance

def test := decide (D.line i)

structure Checked (N : ℕ) : Prop where
  base : D.term 0=1
  empty : D.mask 0=0
  rows : Holds D.test 0 N

variable {D i} {N : ℕ} {a : ℕ → ℤ}

theorem lift_sum (h : ∀ j≤i, a j=↑(D.term j)) (j : ℕ) (hj : j<i) :
    markP a j = ↑(D.plus j) := by
  rw [markP,h _ hj.le,h _ (by omega),plus,Nat.cast_add]

theorem follow (r : Pathway a) (h : ∀ j≤i, a j=↑(D.term j))
    (p : Pending a i (D.mask i)) (row : D.line i) :
    a (i+1)=↑(D.term (i+1)) ∧ Pending a (i+1) (D.mask (i+1)) := by
  obtain ⟨larger,cut,lower,upper,clear,update,old⟩ := row
  have hp : 0<D.dist i := Nat.sub_pos_of_lt larger
  have here := h i le_rfl
  have endpt : a i + ↑(D.dist i) = ↑(D.term (i+1)) := by unfold dist; omega
  have eq : a (i+1)=a i+↑(D.dist i) := by
    refine step_eq r p hp clear ?_ ?_
    · intro j hj
      rw [endpt]
      by_cases c : j<D.cut i
      · have z := lower (by omega)
        have m := (markP_mono r).monotone (show j≤D.cut i-1 by omega)
        rw [lift_sum h (D.cut i-1) (by omega)] at m
        omega
      have z := upper (by omega)
      have m := (markP_mono r).monotone (show D.cut i≤j by omega)
      rw [lift_sum h (D.cut i) (by omega)] at m
      omega
    intro t ht lt
    rcases old (t-1) (by omega) with blocked|⟨b,_,l,z⟩
    · exact Or.inl blocked
    refine Or.inr ⟨D.cut i-1-b,by omega,?_⟩
    rw [lift_sum h _ (by omega),z]
    omega
  rw [update]
  exact ⟨eq.trans endpt,p.next hp eq⟩

theorem Checked.correct (c : D.Checked N) (r : Pathway a) (i : ℕ) (hi : i≤N) :
    a i=↑(D.term i) ∧ Pending a i (D.mask i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [c.base,c.empty]
      exact ⟨by simpa using r.first,initial _⟩
    | succ i =>
      exact follow r (fun j hj => (ih j (by omega) (by omega)).1)
        (ih i (by omega) (by omega)).2 (of_decide_eq_true (c.rows i (by omega) hi))

def unpack (words : ℕ → ℕ) : PrefixData :=
  let row (j : ℕ) := words (j/128) >>> (64*(j%128))
  { term := fun j => row j % 131072
    mask := fun j => (row j >>> 17) % 134217728
    cut := fun j => (row j >>> 44) % 65536 }

end PrefixData

def splitAt (cut : ℕ) (l r : ℕ → ℕ) (i : ℕ) := if i<cut then l i else r i
def leaf (data : ℕ) (_ : ℕ) := data

end Greedy.Mixed.Exact

module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

/-!
# Increasing streams and their short consecutive sums
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

/-- A stream is indexed from zero, and its values start at one or higher. -/
structure Stream where
  val : ℕ → ℕ
  inc : StrictMono val
  pos : ∀ i, 0 < val i

instance : CoeFun Stream (fun _ => ℕ → ℕ) := ⟨Stream.val⟩

namespace Stream

def has (a : Stream) (z : ℕ) : Prop := ∃ i, a i = z

def raw (a : Stream) (k i : ℕ) : ℕ :=
  a i + a (i+1) + if k = 3 then a (i+2) else 0

def series (a : Stream) (k : ℕ) : Stream where
  val := a.raw k
  inc := by
    intro i j e
    have p := a.inc e
    have q := a.inc (show i+1 < j+1 by omega)
    have r := a.inc (show i+2 < j+2 by omega)
    simp only [raw]
    split <;> omega
  pos := by
    intro i
    have := a.pos i
    unfold raw
    omega

@[simp] theorem pair (a : Stream) (i : ℕ) :
    a.series 2 i = a i + a (i+1) := by simp [series,raw]

@[simp] theorem triple (a : Stream) (i : ℕ) :
    a.series 3 i = a i + a (i+1) + a (i+2) := by simp [series,raw]

theorem between (a : Stream) {k : ℕ} (hk : k = 2 ∨ k = 3) (i : ℕ) :
    k*a i ≤ a.series k i ∧ a.series k i ≤ k*a (i+(k-1)) := by
  have p := a.inc (show i < i+1 by omega)
  have q := a.inc (show i+1 < i+2 by omega)
  rcases hk with rfl|rfl
  · rw [pair]
    change 2 * a i ≤ _ ∧ _ ≤ 2 * a (i+1)
    omega
  · rw [triple]
    change 3 * a i ≤ _ ∧ _ ≤ 3 * a (i+2)
    omega

theorem span (a : Stream) {k i j : ℕ} (hk : k = 2 ∨ k = 3) (lt : i < j) :
    a (j+(k-1)) + a.series k i ≤ a i + a.series k j := by
  have p := a.inc.monotone (show i+1 ≤ j from lt)
  rcases hk with rfl|rfl
  · rw [show (2:ℕ)-1=1 by rfl,pair,pair]
    omega
  · rw [show (3:ℕ)-1=2 by rfl,triple,triple]
    by_cases e : j=i+1
    · subst j
      rw [show i+1+1=i+2 by rfl,show i+1+2=i+3 by rfl]
      omega
    have u := a.inc.monotone (show i+2 ≤ j by omega)
    have v := a.inc.monotone (show i+1 ≤ j+1 by omega)
    omega

theorem separated (a : Stream) {k i j : ℕ} (hk : k = 2 ∨ k = 3) (lt : i < j) :
    a.series k i + k ≤ a.series k j := by
  have u := a.inc lt
  have v := a.inc (show i+1 < j+1 by omega)
  have t := a.inc (show i+2 < j+2 by omega)
  rcases hk with rfl|rfl <;> simp only [pair,triple] <;> omega

/-- Exactly the three exclusion hypotheses used in this argument. -/
structure Free (a : Stream) : Prop where
  short : ∀ k, k = 2 ∨ k = 3 → ∀ i, ¬a.has (a.series k i)
  four : ∀ i, ¬a.has (a i + a (i+1) + a (i+2) + a (i+3))

end Stream

end Greedy.Harmonic

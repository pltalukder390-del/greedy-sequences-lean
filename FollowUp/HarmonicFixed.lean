module

public import FollowUp.HarmonicCheck
public import FollowUp.HarmonicTheorem

/-!
# The coefficient 6146501964/10000000000 from a finite table test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

namespace Table

def code (b : ℕ) (U : Finset ℕ) : ℕ := ∑ i ∈ U, b^i

def get (T : Array ℤ) (i : ℕ) : ℤ := T[i]?.getD 0

/-- The first eight entries are the common denominator, the two caps, the
two long-gap values and the three bounds. Positions start at zero. -/
def header : Array ℤ :=
  #[10000000000,6146501962,2,6180144068,831323736,10299990251,3216810494,35587433448]

def margin : Margin := ⟨10299990251,3216810494,35587433448⟩

def sheet (T : Array ℤ) : Sheet where
  w := 10
  m := 6
  D := 10000000000
  cap := fun k => if k = 2 then 6146501962 else 2
  flat := fun k => get T (3+(k-2))
  phi := fun k r V => get T (8 + ((k-2)*6+r)*1024 + code 2 V)
  fee := fun r V j => get T (12296 + (r*1024 + code 2 V)*10 + j)
  shift := fun k r U V => get T (73736 + ((k-2)*6+r)*19683 + code 3 U + 2*code 3 V)
  bridge := fun r U => get T (309932 + r*1024 + code 2 U)

def accepts (T : Array ℤ) : Bool :=
  T.size == 316076 && T.extract 0 8 == header && audit (sheet T) margin

theorem sound {T : Array ℤ} (h : accepts T = true) : Sound (sheet T) margin := by
  rw [accepts,Bool.and_eq_true] at h
  exact audit_sound h.2

def Valid : Prop := ∃ T, accepts T = true

theorem numbers (T : Array ℤ) :
    (sheet T).D = 10000000000 ∧ (sheet T).cap 2 + (sheet T).cap 3 = 6146501964 ∧
      (sheet T).intercept margin = 566885612206 := by
  norm_num [sheet,Sheet.intercept,margin]

end Table

/-- Positive integer sequences with just the exclusions for lengths two,
three and four. There is no hypothesis on the existence of a density. -/
theorem uniform_bound (cert : Table.Valid) {a : Stream} (hf : a.Free)
    {X N : ℕ} (px : 0 < X) (le : X ≤ N) :
    10000000000 * mass a X N ≤ 6146501964 * Real.log ((N:ℝ)/X) + 566885612206 := by
  obtain ⟨T,hT⟩ := cert
  have h := harmonic_bound (Table.sound hT) hf px le
  obtain ⟨s,l,b⟩ := Table.numbers T
  rw [s,l,b] at h
  push_cast at h
  exact h

end Greedy.Harmonic

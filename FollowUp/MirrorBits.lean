module

public import FollowUp.MirrorCheck
public import FollowUp.MirrorTriple

/-!
# Bit masks for finite prefixes and periodic suffixes
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

def coded (b m : ℤ) (pref mask : ℕ) (x : ℤ) : Bool :=
  if x ≤ 0 then false else
    if x < b then pref.testBit x.toNat else mask.testBit (x%m).toNat

def pattern (mask : ℕ) (t : ℤ) := mask.testBit t.toNat = true

variable {b m p g q l : ℤ} {pref mask : ℕ}

theorem coded_tail (hb : 0 < b) (x : ℤ) (hx : b ≤ x) :
    setOfBits (coded b m pref mask) x ↔ pattern mask (x%m) := by
  simp [coded,setOfBits,pattern,show ¬x ≤ 0 by omega,show ¬x < b by omega]

theorem coded_valid (hp : 0 < p) (hg : 0 < g) (hb : 0 < b) (hm : 0 < m)
    (v : verify p g b m (coded b m pref mask) = true) :
    Valid p (setOfBits (coded b m pref mask)) ∧
      ∀ x, setOfBits (coded b m pref mask) x →
        ∃ y, Local p g (setOfBits (coded b m pref mask)) x y := by
  apply verify_sound hp hm hg _ _ v
  · intro x hx
    by_contra! lo
    simp [setOfBits,coded,lo] at hx
  intro x hx
  rw [coded_tail hb x hx,coded_tail hb (x+m) (by omega),Int.add_emod_right]

def triBit (q l t : ℤ) : Bool :=
  decide ((l ≤ t ∧ t ≤ q) ∨ (q+2 ≤ t ∧ t ≤ 2*q+l) ∨ (3*q+1 ≤ t ∧ t ≤ 3*q+2))

def matchTri (q l : ℤ) (mask : ℕ) : Bool :=
  everyTo (fun j => mask.testBit (j-1).toNat == triBit q l (j-1)) (4*q+1).toNat

theorem match_tri (h : matchTri q l mask = true) (t : ℤ) (lo : 0 ≤ t) (hi : t < 4*q+1) :
    pattern mask t ↔ tri q l t := by
  unfold matchTri at h
  have a := every_sound h (t+1) (by omega) (by omega)
  rw [add_sub_cancel_right,beq_iff_eq] at a
  rw [pattern,a]
  simp only [triBit,decide_eq_true_eq,tri]

def mismatch (b m : ℤ) (pref mask : ℕ) :=
  coded b m pref mask (b-1) ≠ mask.testBit ((b-1)%m).toNat

theorem coded_exact (hb : 0 < b) (hm : 0 < m) (T : ℤ → Prop)
    (prim : Primitive T m) (same : ∀ t, 0 ≤ t → t < m → (pattern mask t ↔ T t))
    (bad : mismatch b m pref mask) : Exact (setOfBits (coded b m pref mask)) b m T := by
  have eq (x : ℤ) := same (x%m) (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)
  refine exact_from hm prim (fun x hx => (coded_tail hb x hx).trans (eq x)) ?_
  rw [← eq]
  unfold mismatch at bad
  unfold setOfBits pattern
  cases h : coded b m pref mask (b-1) <;> cases k : mask.testBit ((b-1)%m).toNat <;>
    simp [h,k] at *

/-- Finite test of primitivity, used for the exceptional length 114. -/
def primTest (m : ℤ) (mask : ℕ) := everyTo (fun d => someTo
    (fun j => mask.testBit (j-1).toNat != mask.testBit ((j-1+d)%m).toNat)
    m.toNat) (m-1).toNat

theorem primitive_bits (h : primTest m mask = true) : Primitive (pattern mask) m := by
  intro d lo hi same
  unfold primTest at h
  obtain ⟨j,l,r,e⟩ := some_sound (every_sound h d lo (by omega))
  have a := same (j-1) (by omega)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at a
  unfold pattern at a
  cases c : mask.testBit (j-1).toNat <;> cases k : mask.testBit ((j-1+d)%m).toNat <;>
    rw [c,k] at a e <;> simp at a e

end Greedy.Mirror

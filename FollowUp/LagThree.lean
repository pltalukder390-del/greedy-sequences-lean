module

public import FollowUp.LagUnit
public import FollowUp.LagLetters

/-!
# Explicit three-state machine for two adjacent terms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def pair (m n : Bool) := if m then initial else core false false false n

noncomputable def pairKey (a : ℕ → ℤ) (n : ℕ) := pair (bit a n) (bit a (n+1))

def pairStep (t : ℕ) (f : Frame) (s : Bool) (j : ℕ) :=
  let c := !f.miss && !f.high
  pair (decide (j=0) && if s then c else f.miss)
       (decide (j+1=t) && if s then f.high else c)

variable {t j n : ℕ} {a : ℕ → ℤ}

theorem Law.pair_prop (p : Law t t 1 a) (n : ℕ) :
    (pairKey a n).miss = bit a n ∧ (pairKey a n).high = bit a (n+1) := by
  unfold pairKey pair
  split
  next h =>
    have u := p.no_two (Int.natCast_nonneg n) ((bit_eq _ _).mp h)
    simp only [Lag.initial,h,true_and]
    exact (Bool.eq_false_iff.mpr (fun e => u ((bit_eq _ _).mp e))).symm
  next h =>
    simp [core,Bool.eq_false_iff.mpr h]

theorem Law.pair_trans (p : Law t t 1 a) (n : ℕ) (s : Bool) (r : j<t) :
    pairKey a (2*t*n+(shift t s+j))=pairStep t (pairKey a n) s j := by
  have lo : 0 ≤ (n:ℤ) := by omega
  have h (m : ℤ) (hm : 0 ≤ m) : bit a (t*(2*m))=bit a m :=
    Bool.eq_iff_iff.mpr (by rw [bit_eq,bit_eq,p.unit0 hm])
  have g : bit a (t*(2*(n:ℤ)+1))=(!bit a n && !bit a (n+1)) := by
    apply Bool.eq_iff_iff.mpr
    rw [bit_eq,p.unit1 lo,Bool.and_eq_true]
    simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,bit_eq]
  simp only [pairStep,(p.pair_prop n).1,(p.pair_prop n).2]
  conv => lhs; unfold pairKey; rw [child_cast]
  have e : decide ((j:ℤ)=0) = decide (j=0) := boolean_eq (by omega)
  have v : decide ((j:ℤ)+1=t) = decide (j+1=t) := boolean_eq (by omega)
  have b (z : ℤ) (l : 0 ≤ z) := p.unitbits l (Int.natCast_nonneg j) (by omega)
  cases s
  · obtain ⟨x,y⟩ := b (2*n) (by omega)
    simp only [center,shift,Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,x,y,e,v,h _ lo,g]
  · obtain ⟨x,y⟩ := b (2*n+1) (by omega)
    rw [show 2*(n:ℤ)+1+1=2*((n:ℤ)+1) by omega] at y
    rw [show center t n + (shift t true:ℤ)=t*(2*(n:ℤ)+1) by simp [shift,center]; ring]
    simp only [ite_true,x,y,e,v,g,h _ (by omega : 0 ≤ (n:ℤ)+1)]

theorem Law.unit_system (p : Law t t 1 a) : System t a (pairKey a) (pairStep t) := by
  refine ⟨p.left,?_,?_,fun n s _ l => p.pair_trans n s l⟩
  · simp [pairKey,pair,p.zero]
  · intro n
    rw [(p.pair_prop n).1,Bool.eq_false_iff,ne_eq,bit_eq,Hole,not_not]

theorem pair_similar {b c : ℕ} (h : Fits 0 b 0 c) :
    Similar (0+b+1) (0+c+1) (pairStep (0+b+1)) (pairStep (0+c+1)) := by
  apply h.similar
  intro j _ r _ eq f s
  have e := eq.last
  unfold pairStep
  rw [boolean_eq eq.zero,boolean_eq (show j+1=0+b+1 ↔ r+1=0+c+1 by omega)]

def unitList : Finset Frame :=
  {initial,core false false false false,core false false false true}

theorem pair_cert (m : ℕ) (l : 1 ≤ m) (r : m ≤ 3) : Cert m (pairStep m) unitList 3 := by
  rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl <;> decide

theorem Law.adjacent (p : Law t t 1 a) : Minimal a (2*t) 3 := by
  have h := shrink 0 (t-1)
  rw [show cut 0 (t-1)=0 by simp [cut]] at h
  have c := pair_similar h
  rw [show 0+(t-1)+1=t by have := p.left; omega] at c
  exact c.minimal p.unit_system (pair_cert _ (by omega) (by unfold cut; omega))

end Greedy.Lag

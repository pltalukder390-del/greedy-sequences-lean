module

public import FollowUp.LagImage

/-!
# The two central tests for equal coefficients
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

variable {a : ℕ → ℤ} {t d : ℕ} {k m : ℤ}

theorem Law.even0 (p : Law t t d a) (bound : d ≤ 2*t)
    (ek : (d:ℤ)=2*k) (pm : 0 < m) :
    Hole a (t*(2*m)) ↔ Clean a d (m-k) ∨ (d=2*t ∧ Double a d (m-k-1)) := by
  rw [p.scale bound (by omega)]
  constructor
  · rintro (⟨z,h,e⟩|⟨_,_,e⟩|⟨l,z,h,e⟩)
    · exact Or.inl ((show z=m-k by omega) ▸ h)
    · omega
    · exact Or.inr ⟨l,(show z=m-k-1 by omega) ▸ h⟩
  · rintro (h|⟨l,h⟩)
    · exact Or.inl ⟨_,h,by omega⟩
    · exact Or.inr (Or.inr ⟨l,_,h,by omega⟩)

theorem Law.even1 (p : Law t t d a) (bound : d ≤ 2*t)
    (ek : (d:ℤ)=2*k) (pm : 0 ≤ m) :
    Hole a (t*(2*m+1)) ↔ Single a d (m-k) := by
  rw [p.scale bound (by omega)]
  constructor
  · rintro (⟨_,_,e⟩|⟨z,h,e⟩|⟨_,_,_,e⟩)
    · omega
    · exact (show z=m-k by omega) ▸ h
    · omega
  · exact fun h => Or.inr (Or.inl ⟨_,h,by omega⟩)

theorem Law.odd0 (p : Law t t d a) (bound : d < 2*t)
    (ek : (d:ℤ)=2*k+1) (pm : 0 < m) :
    Hole a (t*(2*m)) ↔ Single a d (m-k-1) := by
  rw [p.scale bound.le (by omega)]
  constructor
  · rintro (⟨_,_,e⟩|⟨z,h,e⟩|⟨l,_⟩)
    · omega
    · exact (show z=m-k-1 by omega) ▸ h
    · omega
  · exact fun h => Or.inr (Or.inl ⟨_,h,by omega⟩)

theorem Law.odd1 (p : Law t t d a) (bound : d < 2*t)
    (ek : (d:ℤ)=2*k+1) (pm : 0 ≤ m) :
    Hole a (t*(2*m+1)) ↔ Clean a d (m-k) := by
  rw [p.scale bound.le (by omega)]
  constructor
  · rintro (⟨z,h,e⟩|⟨_,_,e⟩|⟨l,_⟩)
    · exact (show z=m-k by omega) ▸ h
    · omega
    · omega
  · exact fun h => Or.inl ⟨_,h,by omega⟩

theorem Law.start (p : Law t t d a) (pt : 2 ≤ t) (pd : 2 ≤ d)
    {x : ℤ} (hx : 0 < x) (le : x ≤ 3*(t:ℤ)+1) : Occurs a x := by
  apply p.initial hx
  have g := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ d+1 by omega) (Int.natCast_nonneg t)
  omega

theorem Law.at_origin (p : Law t t d a) (pt : 2 ≤ t) (pd : 2 ≤ d)
    (bound : d ≤ 2*t) (pm : 0 < m) (hm : m ≤ 2*(t:ℤ)+1)
    (hz : (d:ℤ)=2*k ∨ (d:ℤ)=2*k+1) :
    (Clean a d (m-k) ↔ k < m) ∧ ¬ Single a d (m-k) ∧
      ¬ Single a d (m-k-1) ∧ ¬ Double a d (m-k-1) := by
  refine ⟨⟨fun c => by have := p.positive c.left; omega,?_⟩,?_,?_,?_⟩
  · rintro g ⟨x,l,r,h⟩
    apply h
    by_cases ht : (2:ℤ)=t
    · have f := p.initial (x := x) (by omega)
      rw [← ht] at f
      exact f (by omega)
    have f := p.initial (x := x) (by omega)
    have g := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ d+1 by omega) (Int.natCast_nonneg t)
    apply f
    omega
  · rintro ⟨h,⟨x,l,r,e⟩,_⟩
    have := p.positive h
    exact e (p.start pt pd (by omega) (by omega))
  · rintro ⟨h,⟨x,l,r,e⟩,_⟩
    have := p.positive h
    exact e (p.start pt pd (by omega) (by omega))
  · rintro ⟨l,h,_⟩
    exact h (p.start pt pd (by omega) (by omega))

end Greedy.Lag

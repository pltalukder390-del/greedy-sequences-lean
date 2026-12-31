module

public import FollowUp.ShapeExtend
public import FollowUp.ShapeOrigin

/-!
# Three suffix lengths recover the complete record
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {n m D : ℤ}

theorem Shape.limits (p : Shape) (D : ℤ) :
    (0 ≤ p.s*(min 0 (1-p.A)) + p.v*p.d) ∧
    p.s*(D+p.B-1-p.d-1)+p.v*p.d < p.s*D ∧
    min 0 (1-p.A) ≤ p.s*(-p.A)+p.v*p.d ∧
    p.s*(D+p.B-p.d-1)+p.v*p.d < p.s*D+p.B-1 := by
  have b := p.base
  have A := p.first
  have B := p.extent
  have h := p.balance
  have f := p.locations
  have r := p.hi
  have g := p.dsmall
  have w := p.dpos
  have e : p.E=0 ∨ (p.E=1 ∧ p.W<p.B-1) := by
    unfold Shape.B Shape.E Shape.W
    split <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · rcases le_total (0:ℤ) (1-p.A) with l|l
    · rw [min_eq_left l,mul_zero,zero_add]
      exact (mul_pos p.vpos p.dpos).le
    · rw [min_eq_right l]
      linarith
  · unfold Shape.B
    rcases e with v|⟨v,_⟩ <;> rw [v] <;> linarith
  · apply (min_le_right _ _).trans
    linarith
  · rcases e with v|⟨v,i⟩
    · have e₀ : p.B=p.d-p.A := by unfold Shape.B; omega
      rw [e₀]
      linarith
    · have e₁ : p.B=p.d-p.A+1 := by unfold Shape.B; omega
      rw [e₁] at i ⊢
      linarith

def See (p : Shape) (a : ℕ → ℤ) (n m : ℤ) :=
  (Hole a n ↔ Hole a m) ∧ Same a (p.s*n) (p.s*m) 0 p.s ∧
  Same a (p.s*(p.s*n)) (p.s*(p.s*m)) 0 (p.s*p.s) ∧
  Same a (p.s*(p.s*(p.s*n))) (p.s*(p.s*(p.s*m))) 0 (p.s*(p.s*p.s))

theorem See.symm (w : See p a n m) : See p a m n :=
  ⟨w.1.symm,w.2.1.symm,w.2.2.1.symm,w.2.2.2.symm⟩

theorem Realizes.recover (h : Realizes p a) (pn : 0<n) (pm : 0<m) (w : See p a n m) :
    raw p a n=raw p a m := by
  obtain ⟨e,one,two,three⟩ := w
  have base := p.base
  have l := p.first
  have f := p.extent
  have g := p.dsmall
  have sq : p.s ≤ p.s*p.s := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ p.s by omega) (show 0 ≤ p.s by omega)
  have left (x : ℤ) (px : 0<x) : p.s ≤ p.s*x := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ x by omega) (show 0 ≤ p.s by omega)
  have x := left n pn
  have y := left m pm
  have u := left _ (show 0<p.s*n by omega)
  have v := left _ (show 0<p.s*m by omega)
  obtain ⟨l₁,r₁,_⟩ := p.limits (p.s*p.s)
  have inner := h.enlarge (g.le.trans sq) (min_le_left _ _)
    (show p.s*p.s≤p.s*p.s+p.B-1 by omega) (by omega) (by omega) two three l₁ r₁
  obtain ⟨_,_,l₂,r₂⟩ := p.limits p.s
  exact h.encode pn pm e (h.enlarge g.le (by omega) (by omega) (by omega) (by omega)
    one inner l₂ r₂)

end Greedy.Lag.Below

module

public import FollowUp.ShapeLaw

/-!
# All candidate offsets in the expanded interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

namespace Shape
variable (p : Shape) {x y i : ℤ}

def gateP (p : Shape) : Prop := p.s ≤ p.R+p.v
def gateM (p : Shape) : Prop := p.R+p.v < p.s+p.d+p.E
def gateQ (p : Shape) : Prop := p.R < p.d
def gateN (p : Shape) : Prop := p.R+p.v ≤ p.d
def shared (p : Shape) : Prop := p.A=0 ∧ p.L=0

def within (p : Shape) (j : ℤ) := -p.A≤j ∧ j<p.s+p.B

theorem slots :
    (p.within p.L ↔ p.gateP) ∧ p.within p.W ∧
    (p.within (p.L+p.s) ↔ p.gateM) ∧
    (p.within (p.W+p.s) ↔ p.gateQ) ∧
    (p.within (p.L+2*p.s) ↔ p.gateN) := by
  have := p.hi
  have := p.lo
  have := p.vpos
  have := p.vsmall
  have := p.tight
  have := p.first
  unfold within gateP gateM gateQ gateN L W B E
  split <;> omega

theorem interval (n : ℤ) (pn : 0 < n) (h : p.within i) :
    0 < p.s*n+i := by
  have f := p.dsmall
  have := p.tight
  have low := h.1
  have g := mul_le_mul_of_nonneg_left (show 1≤n by omega) (show 0≤p.s by have := p.base; omega)
  rw [mul_one] at g
  omega

theorem locate (l : 0 < i+p.A) (r : i+p.A < 2*p.s)
    (hx : p.within (i+p.s*(x-y))) : y-1 ≤ x ∧ x ≤ y+1 := by
  have := p.base
  have w := p.extent
  obtain ⟨a,b⟩ := hx
  constructor
  · by_contra! lt
    have g := mul_le_mul_of_nonneg_left (show x-y≤ -2 by omega) (show 0≤p.s by omega)
    rw [mul_neg] at g
    omega
  · by_contra! lt
    have g := mul_le_mul_of_nonneg_left (show 2≤x-y by omega) (show 0≤p.s by omega)
    omega

theorem clean_slot (h : p.within (p.W+p.s*(x-y))) :
    x=y ∨ x=y+1 := by
  have := p.hi
  have := p.lo
  have w := p.locate (i := p.W) (by unfold W; omega) (by unfold W; omega) h
  by_cases e : x=y-1
  · have g := h.1
    rw [show x-y= -1 by omega,mul_neg,mul_one,W] at g
    omega
  omega

theorem shift_slot (h : p.within (p.L+p.s+p.s*(x-y))) :
    x=y-1 ∨ x=y ∨ x=y+1 := by
  have := p.hi
  have := p.lo
  have := p.vpos
  have := p.vsmall
  have w := p.locate (i := p.L+p.s) (by unfold L W; omega) (by unfold L W; omega) h
  omega

end Shape

def Pattern (p : Shape) (a : ℕ → ℤ) (x i : ℤ) :=
  (i=p.L ∧ Shifted p a (x-1)) ∨ (i=p.W ∧ Clear p a x) ∨
  (i=p.L+p.s ∧ Shifted p a x) ∨ (i=p.W+p.s ∧ Clear p a (x+1)) ∨
  (i=p.L+2*p.s ∧ Shifted p a (x+1))

variable {p : Shape} {a : ℕ → ℤ} {n i : ℤ}

theorem Realizes.exact (h : Realizes p a) (pn : 0<n) (l : p.within i) :
    Hole a (p.s*n+i) ↔ Pattern p a (n-p.A) i := by
  rw [h.test _ (p.interval n pn l)]
  have b := p.balance
  constructor
  · rintro (⟨x,c,e⟩|⟨x,m,e⟩)
    · have f : i=p.W+p.s*(x-(n-p.A)) := by linarith
      rcases p.clean_slot (f ▸ l) with rfl|rfl
      · exact Or.inr (Or.inl ⟨by linarith,c⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,c⟩)))
    · have f : i=p.L+p.s+p.s*(x-(n-p.A)) := by unfold Shape.L; linarith
      rcases p.shift_slot (f ▸ l) with rfl|rfl|rfl
      · exact Or.inl ⟨by linarith,m⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith,m⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith,m⟩)))
  · rintro (⟨e,m⟩|⟨e,c⟩|⟨e,m⟩|⟨e,c⟩|⟨e,m⟩)
    · exact Or.inr ⟨_,m,by unfold Shape.L at e; linarith⟩
    · exact Or.inl ⟨_,c,by linarith⟩
    · exact Or.inr ⟨_,m,by unfold Shape.L at e; linarith⟩
    · exact Or.inl ⟨_,c,by linarith⟩
    · exact Or.inr ⟨_,m,by unfold Shape.L at e; linarith⟩

end Greedy.Lag.Below

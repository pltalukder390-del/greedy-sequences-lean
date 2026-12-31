module

public import FollowUp.LagImage

/-!
# Numerical parameters below the coefficient sum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

/-- Positive remainders allow us to include the case of divisibility. -/
structure Shape where
  s : ℤ
  v : ℤ
  d : ℤ
  A : ℤ
  R : ℤ
  vpos : 0 < v
  vsmall : v < s
  dpos : 0 < d
  dsmall : d < s
  first : 0 ≤ A
  tight : A < d
  low : A < v
  lo : 1 ≤ R
  hi : R < s
  split : v*d = (s-1)*A+R

def leftWidth (s v d : ℤ) := (v*d-1)/(s-1)
def residue (s v d : ℤ) := (v*d-1)%(s-1)+1

def shape (s v d : ℤ) (hv : 0 < v) (vs : v < s) (hd : 0 < d) (ds : d < s) : Shape := by
  have sm : 0 < s-1 := by omega
  have g := Int.emod_nonneg (v*d-1) sm.ne'
  have u := Int.emod_lt_of_pos (v*d-1) sm
  have e : v*d=(s-1)*leftWidth s v d + residue s v d := by
    unfold leftWidth residue
    have := Int.emod_add_mul_ediv (v*d-1) (s-1)
    omega
  refine ⟨s,v,d,leftWidth s v d,residue s v d,hv,vs,hd,ds,?_,?_,?_,by unfold residue; omega,
    by unfold residue; omega,e⟩
  · apply Int.ediv_nonneg _ sm.le
    have := mul_pos hv hd
    omega
  · apply (mul_lt_mul_iff_right₀ sm).mp
    have f := mul_le_mul_of_nonneg_right (show v ≤ s-1 by omega) hd.le
    unfold residue at e
    omega
  · apply (mul_lt_mul_iff_right₀ sm).mp
    have f := mul_le_mul_of_nonneg_left (show d ≤ s-1 by omega) hv.le
    rw [mul_comm v (s-1)] at f
    unfold residue at e
    omega

namespace Shape

def E (p : Shape) : ℤ := if p.R<p.d then 1 else 0
def B (p : Shape) := p.d-p.A+p.E
def W (p : Shape) := p.R-p.A
def L (p : Shape) := p.W+p.v-p.s
def firstHole (p : Shape) := p.s+p.v*p.d

variable (p : Shape)

theorem base : 2 ≤ p.s := by have := p.dpos; have := p.dsmall; omega

theorem balance : p.v*p.d=p.s*p.A+p.W := by
  rw [p.split,W]
  ring

theorem first_lower : p.s+p.d ≤ p.firstHole := by
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ p.v from p.vpos) p.dpos.le
  rw [one_mul] at h
  unfold firstHole
  omega

theorem extent : 1 ≤ p.B ∧ p.A+p.B < p.s := by
  have := p.tight
  have := p.dsmall
  have f : p.R<p.d → p.d+1 < p.s := by
    intro g
    by_contra! b
    have e : p.d=p.s-1 := by omega
    have h := p.split
    rw [e,mul_comm p.v] at h
    have k := mul_le_mul_of_nonneg_left (show p.A+1 ≤ p.v by have := p.low; omega)
      (show 0 ≤ p.s-1 by have := p.base; omega)
    rw [mul_add,mul_one] at k
    omega
  unfold B E
  split <;> omega

theorem locations :
    -p.s < p.L ∧ p.L<p.W ∧ p.W<p.L+p.s ∧ p.W < p.s ∧ -p.A<p.W := by
  have := p.vpos
  have := p.low
  have := p.vsmall
  have := p.hi
  have := p.lo
  have := p.first
  unfold L W
  omega

theorem carry : p.R<p.d → 0<p.A := by
  intro h
  have := p.first
  by_contra! g
  have u := p.balance
  rw [show p.A=0 by omega,mul_zero,W] at u
  have w := p.first_lower
  unfold firstHole at w
  omega

theorem double_carry : p.R<p.d → p.s ≤ p.R+p.v → 2≤p.A := by
  intro h w
  have := p.carry h
  by_contra! bad
  have e := p.split
  rw [show p.A=1 by omega,mul_one] at e
  have v : p.s-1 ≤ p.v+p.d-2 := by omega
  have l : p.s-1-p.d ≥ 0 := by have := p.dsmall; omega
  have f := mul_nonneg (show 0 ≤ p.d-1 by have := p.dpos; omega) l
  have m := mul_le_mul_of_nonneg_right v p.dpos.le
  linarith

end Shape

end Greedy.Lag.Below

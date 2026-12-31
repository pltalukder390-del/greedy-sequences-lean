module

public import FollowUp.ShapeSpectrum

/-!
# Initial arithmetic progressions of missing values at long lags
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

structure Params where
  s : ℤ
  v : ℤ
  d : ℤ
  base : 2≤s
  pos : 0<v
  small : v<s
  long : s≤d

namespace Params
variable (p : Params)

def H := p.s+p.v*p.d
def mark (x e : ℤ) := p.s*x+p.v*(p.d+e)

theorem first_bound : p.s+p.d ≤ p.H := by
  have := p.base
  have := p.long
  have r := mul_le_mul_of_nonneg_right (show 1≤p.v from p.pos) (show 0≤p.d by omega)
  rw [one_mul] at r
  unfold H
  omega

theorem here (k : ℤ) : p.mark (1+k) 0=p.H+p.s*k := by unfold H mark; ring
theorem shift (x e : ℤ) : p.mark (x+1) e=p.mark x e+p.s := by unfold mark; ring

end Params

/-- The bijective enumeration is recorded with ranks starting at one. -/
structure Data (p : Params) (a : ℕ → ℤ) : Prop where
  zero : Hole a 0
  far : ∀ {x y}, 0<x → x<y → Hole a x → Hole a y → x+p.s≤y
  before : ∀ {x}, 0<x → x<p.H → ¬Hole a x
  rank : ∀ {x}, 0<x → x<p.H → a (x-1).toNat=x
  jump : ∀ {x i}, a i=x → Hole a (x+1) → a (i+1)=x+2
  walk : ∀ {x i} (k : ℕ), a i=x → ¬Any a (x+1) (x+k) → a (i+k)=x+k
  forbid : ∀ {x e i}, a i=x → a (i+p.d.toNat)=x+p.d+e → Hole a (p.mark x e)

variable {p : Params} {a : ℕ → ℤ} {u v d : ℕ} {x : ℤ}

def params (h : Law u v d a) (hd : u+v≤d) : Params :=
  ⟨↑u+↑v,v,d,by have := h.left; have := h.right; omega,by have := h.right; omega,
    by have := h.left; omega,by omega⟩

theorem data (h : Law u v d a) (hd : u+v≤d) : Data (params h hd) a := by
  let p := params h hd
  have hp : p.H=(u:ℤ)+v*((d:ℤ)+1) := by
    change ((u:ℤ)+v)+v*d = _
    ring
  have init {x : ℤ} (l : 0<x) (r : x<p.H) := h.initial l (r.trans_eq hp)
  refine ⟨?_,?_,fun l r b => b (init l r),?_,?_,?_,?_⟩
  · rintro ⟨i,e⟩
    have := h.pos i
    omega
  · intro x y pos lt hx hy
    have := h.far pos lt hx hy
    change x+((u:ℤ)+v)≤y
    omega
  · intro x l r
    obtain ⟨i,g⟩ := init (show 0<1 by omega) (show 1<p.H by change x<p.H at r; omega)
    have low := h.step 0 i
    rw [zero_add,g] at low
    have := h.pos 0
    have one : a 0=1 := by omega
    have w := h.walk 0 (x-1).toNat (by
      rintro ⟨y,ly,uy,t⟩
      change x<p.H at r
      exact t (init (by omega) (by omega)))
    rw [zero_add] at w
    omega
  · rintro x i rfl m
    exact h.jump _ m
  · rintro x i k rfl z
    exact h.walk i k z
  · intro x e i g t
    change a (i+(d:ℤ).toNat)=x+↑d+e at t
    rw [Int.toNat_natCast] at t
    have pos := h.pos i
    have nn := h.pos (i+d)
    have eq : (params h hd).mark x e=(u:ℤ)*a i+v*a (i+d) := by
      change ((u:ℤ)+v)*x+v*((d:ℤ)+e)=_
      rw [t,g]
      ring
    rw [eq]
    exact (h.mark _ (add_pos (mul_pos (by have := h.left; omega) pos)
      (mul_pos (by have := h.right; omega) nn))).mpr ⟨i,rfl⟩

theorem Data.line (h : Data p a) (l : 0<x) (r : x+p.d<p.H) :
    Hole a (p.mark x 0) := by
  have := p.base
  have := p.long
  apply h.forbid (h.rank l (by omega))
  rw [show (x-1).toNat+p.d.toNat=(x+p.d-1).toNat by omega,h.rank (by omega) r,add_zero]

theorem Data.first (h : Data p a) : Hole a p.H := by
  have := p.first_bound
  have := p.base
  have e := h.line (x:=1) (by omega) (by omega)
  simpa [Params.mark,Params.H] using e

end Greedy.Lag.Edge

module

public import FollowUp.EdgeData

/-!
# Offsets of the first two jumps in the progression of missing values
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

variable {p : Params} {a : ℕ → ℤ} {t x : ℤ}

theorem Data.next (h : Data p a) (l : 0≤t) (u : t≤p.s-2) :
    a (p.H-1+t).toNat=p.H+1+t := by
  have := p.base
  have := p.long
  have := p.first_bound
  have first := h.rank (x:=p.H-1) (by omega) (by omega)
  have w := h.jump first (by simpa using h.first)
  have e := h.walk t.toNat w (by
    rintro ⟨i,r,b,z⟩
    have := h.far (by omega) (by omega) h.first z
    omega)
  rw [show (p.H-1-1).toNat+1+t.toNat=(p.H-1+t).toNat by omega] at e
  omega

theorem Data.first_shift (h : Data p a) (l : 0≤t) (u : t≤p.s-2) :
    Hole a (p.mark (p.H-p.d+t) 1) := by
  have := p.base
  have := p.long
  have := p.first_bound
  apply h.forbid (h.rank (by omega) (by omega))
  rw [show (p.H-p.d+t-1).toNat+p.d.toNat=(p.H-1+t).toNat by omega,h.next l u]
  omega

theorem Data.second (h : Data p a) (w : 3≤p.s) : Hole a (p.H+p.s) := by
  have := p.first_bound
  have e := h.line (x:=1+1) (by omega) (by omega)
  rwa [p.here,mul_one] at e

theorem Data.more (h : Data p a) (w : 3≤p.s) (l : 0≤t) (u : t≤p.s-2) :
    a (p.H+p.s-2+t).toNat=p.H+p.s+1+t := by
  have := p.long
  have := p.first_bound
  have prev := h.next (t:=p.s-2) (by omega) le_rfl
  have e := h.jump prev (by rw [show p.H+1+(p.s-2)+1=p.H+p.s by omega]; exact h.second w)
  have r := h.walk t.toNat e (by
    rintro ⟨i,r,b,z⟩
    have := h.far (by omega) (by omega) (h.second w) z
    omega)
  rw [show (p.H-1+(p.s-2)).toNat+1+t.toNat=(p.H+p.s-2+t).toNat by omega] at r
  omega

theorem Data.second_shift (h : Data p a) (w : 3≤p.s) (l : 0≤t) (r : t≤p.d-p.s)
    (u : t≤p.s-2) : Hole a (p.mark (p.H-p.d+p.s-1+t) 2) := by
  have := p.first_bound
  have := p.long
  apply h.forbid (h.rank (by omega) (by omega))
  rw [show (p.H-p.d+p.s-1+t-1).toNat+p.d.toNat=(p.H+p.s-2+t).toNat by omega,h.more w l u]
  omega

end Greedy.Lag.Edge

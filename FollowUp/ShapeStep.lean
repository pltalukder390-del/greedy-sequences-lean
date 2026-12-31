module

public import FollowUp.ShapeCode

/-!
# Preservation of the five-slot record under digit appending
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {x y l r b c n m j : ℤ}

theorem Same.symm (w : Same a x y l r) : Same a y x l r :=
  fun i lo hi => (w i lo hi).symm

theorem Same.exists_iff (w : Same a x y l r) (lo : l≤b) (hi : c<r) :
    Any a (x+b) (x+c) ↔ Any a (y+b) (y+c) := by
  constructor
  · rintro ⟨z,f,g,h⟩
    exact ⟨y+(z-x),by omega,by omega,(w (z-x) (by omega) (by omega)).mp
      (by rwa [show x+(z-x)=z by omega])⟩
  · rintro ⟨z,f,g,h⟩
    exact ⟨x+(z-y),by omega,by omega,(w (z-y) (by omega) (by omega)).mpr
      (by rwa [show y+(z-y)=z by omega])⟩

theorem Same.move (w : Same a x y l r) {u v t : ℤ} (lo : l≤t+u) (hi : t+v≤r) :
    Same a (x+t) (y+t) u v := by
  intro j g h
  rw [add_assoc,add_assoc y]
  exact w _ (by omega) (by omega)

theorem Same.clear (w : Same a x y l r) (px : 0<x+b) (py : 0<y+b)
    (lo : l≤b) (hi : b+p.d<r) :
    Clear p a (x+b) ↔ Clear p a (y+b) := by
  unfold Clear
  rw [add_assoc,add_assoc y,w.exists_iff lo hi]
  simp [px,py]

theorem Same.shift (w : Same a x y l r) (px : 0<x+b) (py : 0<y+b)
    (lo : l≤b+1) (hi : b+p.d<r) :
    Shifted p a (x+b) ↔ Shifted p a (y+b) := by
  unfold Shifted
  simp only [add_assoc,w.exists_iff lo hi,px,py]

theorem Shape.high (p : Shape) (pn : 0<n) (lo : 0≤j) : p.A+1 < p.s*n+j := by
  have g := mul_le_mul_of_nonneg_left (show 1≤n by omega) (show 0≤p.s by have := p.base; omega)
  rw [mul_one] at g
  have := p.tight
  have := p.dsmall
  omega

theorem Same.raw_eq (w : Same a x y 0 (p.d+p.E+1)) (px : 1<x) (py : 1<y) :
    raw p a (x+p.A)=raw p a (y+p.A) := by
  have low := p.first
  have hi := p.tight
  have non : 0≤p.E := by unfold Shape.E; split <;> omega
  simp only [raw,add_sub_cancel_right,Code.mk.injEq,yes_eq,true_and]
  refine ⟨w _ low (by omega),and_congr_right (fun _ => ?_),?_,and_congr_right (fun _ => ?_),
    and_congr_right (fun g => ?_),and_congr_right (fun g => ?_)⟩
  · simp only [sub_eq_add_neg]
    exact w.shift (by omega) (by omega) (by omega) (by omega)
  · simpa using (w.clear (p:=p) (b:=0) (by omega) (by omega) (by omega) (by omega))
  · simpa using (w.shift (p:=p) (b:=0) (by omega) (by omega) (by omega) (by omega))
  · have e : p.E=1 := ite_eq_left (show p.R<p.d from g)
    exact w.clear (by omega) (by omega) (by omega) (by omega)
  · have e : p.E=1 := ite_eq_left (show p.R<p.d by
      unfold Shape.gateN at g; have := p.vpos; omega)
    exact w.shift (by omega) (by omega) (by omega) (by omega)

theorem Realizes.raw_step (h : Realizes p a) (pn : 0<n) (pm : 0<m)
    (e : raw p a n=raw p a m) (lo : 0≤j) (hi : j<p.s) :
    raw p a (p.s*n+j)=raw p a (p.s*m+j) := by
  have w := (h.decode pn pm e).2
  have g : Same a (p.s*n+(j-p.A)) (p.s*m+(j-p.A)) 0 (p.d+p.E+1) :=
    w.move (by omega) (by unfold Shape.B; omega)
  have l := p.high pn lo
  have r := p.high pm lo
  have f := g.raw_eq (by omega) (by omega)
  rwa [add_assoc,add_assoc (p.s*m),sub_add_cancel] at f

end Greedy.Lag.Below

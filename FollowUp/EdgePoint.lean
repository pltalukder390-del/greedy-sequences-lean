module

public import FollowUp.EdgeShift
public import FollowUp.EdgeObserve

/-!
# Separating prefixes by the first missing digit in a block
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

structure Spot (p : Params) (a : ℕ → ℤ) (n i : ℤ) : Prop where
  pos : 0<n
  lo : 0≤i
  hi : i<p.s
  hit : Hole a (p.s*n+i)

def Point (p : Params) (a : ℕ → ℤ) (i : ℤ) :=
  ∃ n, Spot p a n i ∧ ¬Hole a n

def Void (p : Params) (a : ℕ → ℤ) (n : ℤ) :=
  0<n ∧ ¬Hole a n ∧ ∀ i, 0≤i → i<p.s → ¬Hole a (p.s*n+i)

variable {p : Params} {a : ℕ → ℤ} {σ : Type} {F : ℤ → σ} {x y n m i j : ℤ}

theorem Data.different (h : Data p a) (q : Observes p.s a F)
    (x₀ : Spot p a x i) (y₀ : Spot p a y j) (diff : i≠j) : F x≠F y := by
  intro e
  have l := x₀.lo
  have u := x₀.hi
  have v := y₀.lo
  have w := y₀.hi
  have b := p.base
  have := mul_pos (show 0<p.s by omega) y₀.pos
  have z := (q.digit x₀.pos.le y₀.pos.le e l u).mp x₀.hit
  rcases lt_or_gt_of_ne diff with lt|gt
  · have := h.far (by omega) (show p.s*y+i<p.s*y+j by omega) z y₀.hit
    omega
  have := h.far (by omega) (show p.s*y+j<p.s*y+i by omega) y₀.hit z
  omega

theorem Observes.not_root (q : Observes p.s a F) (h : Data p a)
    (l : 0≤x) (w : ¬Hole a x) : F 0≠F x :=
  fun e => w ((q.out le_rfl l e).mp h.zero)

theorem Void.ne (b : Void p a n) (q : Observes p.s a F) (z : Spot p a x i) :
    F n≠F x := fun e => b.2.2 _ z.lo z.hi ((q.digit b.1.le z.pos.le e z.lo z.hi).mpr z.hit)

theorem Spot.positive (g : Spot p a n i) (q : Observes p.s a F) (h : Data p a)
    (d : 0<i) : F 0≠F n := by
  intro e
  have k := (q.digit le_rfl g.pos.le e g.lo g.hi).mpr g.hit
  rw [mul_zero,zero_add] at k
  exact h.before d (by have := p.long; have := p.first_bound; have := g.hi; omega) k

theorem Data.empty (h : Data p a) (l : 0<x) (u : p.s*(x+1)≤p.H) : Void p a x := by
  have b := p.base
  have := mul_le_mul_of_nonneg_right (show 1≤p.s by omega) l.le
  rw [one_mul] at this
  rw [mul_add,mul_one] at u
  exact ⟨l,h.before l (by omega),fun _ z t => h.before (by omega) (by omega)⟩

theorem Data.void_one (h : Data p a) : Void p a 1 := by
  apply h.empty (by omega)
  have := p.first_bound
  have := p.long
  rw [mul_add,mul_one]
  omega

end Greedy.Lag.Edge

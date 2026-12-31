module

public import FollowUp.EdgeBlank

/-!
# Six different states when the first coefficient is one
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

variable {p : Params} {a : ℕ → ℤ} {σ : Type} [Fintype σ] {F : ℤ → σ}

theorem Data.six (h : Data p a) (q : Observes p.s a F) (w : 3≤p.s) (v : p.v=p.s-1) :
    6 ≤ Fintype.card σ := by
  obtain ⟨⟨x,X,U⟩,⟨y,Y,V⟩⟩ := h.two w
  obtain ⟨z,Z,W⟩ := h.third_right w v
  obtain ⟨i,j,k⟩ := p.three (Or.inr v) w
  have xy := h.different q X Y i
  have xz := h.different q X Z j
  have yz := h.different q Y Z k
  have ox := q.not_root h X.pos.le U
  have oy := q.not_root h Y.pos.le V
  have oz := q.not_root h Z.pos.le W
  rcases le_or_gt (p.s+2) p.d with high|low
  · obtain ⟨n,m,b,c,e⟩ := h.blanks w v high q
    exact Edge.six (q.not_root h b.1.le b.2.1) (q.not_root h c.1.le c.2.1) ox oy oz
      e (b.ne q X) (b.ne q Y) (b.ne q Z) (c.ne q X) (c.ne q Y) (c.ne q Z) xy xz yz
  · have b := h.void_one
    have pn : 0≤p.H := by have := p.first_bound; have := p.long; omega
    have neg (t : ℤ) (l : 0<t) (s : ¬Hole a t) : F p.H≠F t := by
      exact fun e => s ((q.out pn l.le e).mp h.first)
    exact Edge.six (h.nonzero w v (by omega) q) (q.not_root h b.1.le b.2.1) ox oy oz
      (neg _ b.1 b.2.1) (neg _ X.pos U) (neg _ Y.pos V) (neg _ Z.pos W)
      (b.ne q X) (b.ne q Y) (b.ne q Z) xy xz yz

end Greedy.Lag.Edge

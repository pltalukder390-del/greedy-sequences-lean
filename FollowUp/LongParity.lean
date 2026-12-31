module

public import FollowUp.LongSides

/-!
# The second length must be even

The shared block is the disjoint union of p negative and q positive
terms. Interlacing gives q=p+1 at the oriented crossing.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Successive Finset Several

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r m n : ℕ} {k t x : ℤ}

theorem split_window (m n : ℕ) (k : ℤ) (b : ℤ → ℤ) :
    win (m+n) b k = win m b k+win n b (k+m) := by
  unfold win
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.cast_add,add_assoc]

theorem split_signs (h : t=k+m) (eq : r=m+n) :
    win r b (k+1) = total (rightSide b t) n-total (leftSide b t) m := by
  have v : total (leftSide b t) m = win m (rev b) (-t) := by
    unfold total win
    exact sum_congr rfl fun i _ => by rw [leftSide,rev,show -(-t+i)=t-i by omega]
  rw [v,mirror,show 1- -t-m=k+1 by omega,eq,split_window,show k+1+m=t+1 by omega]
  change win m b (k+1) + win n b (t+1) = win n b (t+1) - -win m b (k+1)
  omega

namespace Ridge

variable (p : Ridge r b k)
include p

theorem position (c : Cut b t) : k ≤ t ∧ t < k+r := by
  have l := p.inc.lt_iff_lt.mp (p.left.trans c.pos)
  have h := p.inc.lt_iff_lt.mp (c.neg.trans p.right)
  omega

theorem neg_src (c : Cut b t) (hi : x ≤ -b k) (h : Extra (leftSide b t) x) :
    -x=adjacent b t ∨ -x=win (r+1) b k := by
  rcases p.toPlane.extra_neg c h with v|v
  · exact Or.inl v
  have lt : b k < -x := by
    have := p.position c
    by_contra! bad
    exact h.2.1 ⟨(t-k).toNat,by rw [leftSide,show t-((t-k).toNat:ℤ)=k by omega]; omega⟩
  have := h.1
  have := p.right
  have := p.inc (show k+r < k+r+1 by omega)
  exact Or.inr (p.inside lt (by omega) v)

theorem negative_single (c : Cut b t) : Single (leftSide b t) (-b k) := by
  intro x lx y ly hx hy
  have := p.neg_src c lx hx
  have := p.neg_src c ly hy
  have := hx.1
  have := hy.1
  have := p.central c
  omega

theorem numbers (c : Cut b t) (h : t=k+m) (eq : r=m+n) : n=m+1 := by
  have l : leftSide b t m = -b k := by rw [leftSide,show t-m=k by omega]
  have u : rightSide b t n = b (k+r+1) := by rw [rightSide,show t+1+n=k+r+1 by omega]
  have left := p.negative_single c
  have right := p.positive_single c
  rw [← l] at left
  rw [← u] at right
  refine one_more (p.toPlane.negative_side c) (p.toPlane.positive_side c)
    left right (split_signs h eq) p.pos ?_ ?_
  · have v := p.low
    rw [win_first] at v
    omega
  intro rlt
  rw [u]
  exact p.positive_pure c (by omega)

theorem parity : (r+1)%2=0 := by
  obtain ⟨i,l,h⟩ := p.toPlane.origin
  have c : Cut b i := ⟨l,h⟩
  have := p.position c
  let m := (i-k).toNat
  have hm : i=k+m := by unfold m; omega
  have v := p.numbers (n := r-m) c hm (by omega)
  omega

end Ridge

theorem necessary (hr : 2 ≤ r) (h : Run (consecutive 2) (consecutive (r+1)) a)
    (ev : Trap.Eventual (fun n => Occurs a n)) : (r+1)%2=0 := by
  obtain ⟨b,p⟩ := of_eventual hr h ev
  obtain ⟨c,k,q⟩ := p.orient
  exact q.parity

end Greedy.LongPair

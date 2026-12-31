module

public import FollowUp.LongCrossing

/-!
# At most one extra hole near the centre

The adjacent pair straddling zero and the unique central long output
account for all holes without a source on their own side. One of those
two outputs must be zero.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Successive

def rightSide (b : ℤ → ℤ) (t : ℤ) (i : ℕ) := b (t+1+i)
def leftSide (b : ℤ → ℤ) (t : ℤ) (i : ℕ) := -b (t-i)

structure Cut (b : ℤ → ℤ) (t : ℤ) : Prop where
  neg : b t < 0
  pos : 0 < b (t+1)

variable {b : ℤ → ℤ} {r : ℕ} {k t x : ℤ}

theorem reverse_left (b : ℤ → ℤ) (t : ℤ) :
    rightSide (rev b) (-t-1)=leftSide b t := by
  funext i
  rw [rightSide,rev,leftSide,show -(-t-1+1+i)=t-i by omega]

theorem Cut.reverse (c : Cut b t) : Cut (rev b) (-t-1) := by
  exact ⟨by rw [rev,show -(-t-1)=t+1 by omega]; have := c.pos; omega,
    by rw [rev,show -(-t-1+1)=t by omega]; have := c.neg; omega⟩

namespace Plane
variable (p : Plane r b)
include p

theorem positive_side (c : Cut b t) : Side (rightSide b t) := by
  constructor
  · intro i
    exact c.pos.trans_le (p.inc.monotone (show t+1 ≤ t+1+i by omega))
  · intro i j lt
    exact p.inc (show t+1+i < t+1+j by omega)
  intro i j
  unfold pair rightSide
  rw [show t+1+↑(i+1:ℕ)=t+1+i+1 by omega]
  exact p.avoid _ _

theorem negative_side (c : Cut b t) : Side (leftSide b t) := by
  rw [← reverse_left]
  exact p.reverse.positive_side c.reverse

theorem extra_pos (c : Cut b t) (h : Extra (rightSide b t) x) :
    x=adjacent b t ∨ Generated (r+1) b x := by
  have pos := h.1
  have no : ¬ Selected b x := by
    rintro ⟨i,eq⟩
    have := p.inc.lt_iff_lt.mp (show b t < b i by have := c.neg; omega)
    exact h.2.1 ⟨(i-t-1).toNat,by rw [rightSide,show t+1+((i-t-1).toNat:ℤ)=i by omega,eq]⟩
  rcases p.cover x no with ⟨i,eq⟩|g
  · rcases lt_trichotomy i t with l|l|l
    · have := p.inc l
      have := p.inc.monotone (show i+1 ≤ t by omega)
      have := c.neg
      unfold adjacent at eq
      omega
    · exact Or.inl (l ▸ eq.symm)
    apply False.elim
    apply h.2.2
    refine ⟨(i-t-1).toNat,?_⟩
    rw [pair,rightSide,rightSide,show t+1+((i-t-1).toNat:ℤ)=i by omega,
      show t+1+↑((i-t-1).toNat+1:ℕ)=i+1 by omega]
    exact eq
  exact Or.inr g

theorem extra_neg (c : Cut b t) (h : Extra (leftSide b t) x) :
    -x=adjacent b t ∨ Generated (r+1) b (-x) := by
  rw [← reverse_left] at h
  rcases p.reverse.extra_pos c.reverse h with v|⟨i,v⟩
  · rw [adj_mirror,show -(-t-1)-1=t by omega] at v
    exact Or.inl (by omega)
  rw [mirror] at v
  exact Or.inr ⟨1-i-↑(r+1:ℕ),by omega⟩

end Plane

namespace Ridge
variable (p : Ridge r b k)
include p

theorem central (c : Cut b t) : adjacent b t=0 ∨ win (r+1) b k=0 := by
  rcases p.cover 0 p.toPlane.zero with ⟨i,h⟩|h
  · have low : i ≤ t := by
      by_contra! hi
      have := p.inc.monotone (show t+1 ≤ i by omega)
      have := p.inc (show i < i+1 by omega)
      have := c.pos
      unfold adjacent at h
      omega
    have hi : t ≤ i := by
      by_contra! lo
      have := p.inc lo
      have := p.inc.monotone (show i+1 ≤ t by omega)
      have := c.neg
      unfold adjacent at h
      omega
    exact Or.inl (by rwa [show t=i by omega])
  have := p.right
  have := p.inc (show k+r < k+r+1 by omega)
  exact Or.inr (p.inside p.left (by omega) h).symm

theorem pos_src (c : Cut b t) (hi : x ≤ b (k+r+1)) (h : Extra (rightSide b t) x) :
    x=adjacent b t := by
  rcases p.toPlane.extra_pos c h with v|v
  · exact v
  have := h.1
  have := p.left
  have := p.inside (by omega) hi v
  have := p.low
  omega

theorem positive_single (c : Cut b t) : Single (rightSide b t) (b (k+r+1)) :=
  fun _ i _ j x y => (p.pos_src c i x).trans (p.pos_src c j y).symm

theorem positive_pure (c : Cut b t) (lt : win r b (k+1) < -b k) :
    Pure (rightSide b t) (b (k+r+1)) := by
  intro x hi h
  have := p.pos_src c hi h
  have := h.1
  have v := p.central c
  rw [win_first] at v
  omega

end Ridge
end Greedy.LongPair

module

public import FollowUp.SuccessiveCrossing

/-!
# A block with exactly two holes

Inside (b(k), b(k+r)] the only long output is the one at k. The
unique short output there is at k or k+1, depending on the sign of
the sum of the first r-1 shared terms.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive

structure Two (r : ℕ) (b : ℤ → ℤ) (k x y : ℤ) : Prop where
  inc : StrictMono b
  one : b k < x ∧ x ≤ b (k+r) ∧ ¬ Selected b x
  two : b k < y ∧ y ≤ b (k+r) ∧ ¬ Selected b y
  diff : x ≠ y
  cover : ∀ z, b k < z → z ≤ b (k+r) → ¬ Selected b z → z=x ∨ z=y

variable {r : ℕ} {b : ℤ → ℤ} {k i z l t : ℤ}

theorem isolate {f : ℤ → ℤ} (inc : StrictMono f) (before : f (k-1) ≤ l)
    (after : t < f (k+1)) (lo : l < z) (hi : z ≤ t) (eq : f i=z) : z=f k := by
  have := inc.lt_iff_lt.mp (show f (k-1) < f i by omega)
  have := inc.lt_iff_lt.mp (show f i < f (k+1) by omega)
  rw [show k=i by omega,eq]

namespace Crossing
variable (p : Crossing r b k)
include p

theorem previous : win (r+1) b (k-1) < b k := by
  have h := slide (r+1) b (k-1)
  rw [sub_add_cancel,show k-1+↑(r+1:ℕ)=k+r by omega] at h
  have := p.inc (show k-1 < k by omega)
  have := p.low
  have := p.last
  omega

theorem following : b (k+r) < win (r+1) b (k+1) := by
  rw [win_last]
  have := p.inc (show k+r < k+1+r by omega)
  have := p.middle
  omega

theorem long_only (lo : b k < z) (hi : z ≤ b (k+r)) (v : Generated (r+1) b z) :
    z=win (r+1) b k := by
  obtain ⟨i,h⟩ := v
  exact isolate (ordered p.inc (by omega)) p.previous.le p.following lo hi h

theorem two (i : ℤ) (left : win r b (i-1) ≤ b k) (right : b (k+r) < win r b (i+1))
    (low : b k < win r b i) (high : win r b i ≤ b (k+r))
    (ne : win (r+1) b k ≠ win r b i) :
    Two r b k (win (r+1) b k) (win r b i) := by
  have h := p.middle
  have u := p.low
  have v := p.last
  refine ⟨p.inc,⟨by rw [win_first]; omega,by omega,?_⟩,⟨low,high,?_⟩,ne,?_⟩
  · rintro ⟨j,eq⟩
    exact p.avoid' k j eq.symm
  · rintro ⟨j,eq⟩
    exact p.avoid i j eq.symm
  intro y lo hi no
  rcases p.cover y no with ⟨j,t⟩|t
  · exact Or.inr (isolate (ordered p.inc (by have := p.size; omega)) left right lo hi t)
  exact Or.inl (p.long_only lo hi t)

theorem small (h : win r b (k+1) < b (k+r)) :
    Two r b k (win (r+1) b k) (win r b (k+1)) := by
  have a := p.middle
  have v := p.sum_le
  apply p.two
  · rw [show k+1-1=k by omega]
    have := slide r b k
    omega
  · have u := slide r b (k+1)
    have := p.small_first h
    have := p.inc (show k+r < k+1+r by omega)
    omega
  · omega
  · exact h.le
  have := p.low
  omega

theorem large (h : b (k+r) < win r b (k+1)) :
    Two r b k (win (r+1) b k) (win r b k) := by
  have t := p.last
  have v := p.low
  have w := win_last r b k
  have u := win_first r b k
  apply p.two
  · have z := p.previous
    have q := win_last r b (k-1)
    rw [show k-1+r=k+r-1 by omega] at q
    have := p.penultimate h
    omega
  · exact h
  · omega
  · omega
  omega

end Crossing
end Greedy.Successive

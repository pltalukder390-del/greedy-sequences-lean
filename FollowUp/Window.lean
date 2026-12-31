module

public import FollowUp.DoubleHoles

/-!
# The forced eighteen positions around an even end of a gap of three

These contain the fifteen positions in §9.3. For a second rule with
larger output spacing the same statement requires no descent.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.ShortGaps
open Several

variable {a : ℕ → ℤ} {G : Form} {x y m b : ℤ}

def Window (a : ℕ → ℤ) (b : ℤ) : Prop :=
  b%4 = 2 ∧ 9 < b ∧ ∀ y, b-9 ≤ y → y ≤ b+8 →
    (¬ Occurs a y ↔ y = b-2 ∨ y = b-1 ∨ y = b+5)

theorem following (h : Run T G a) (q : Rule G) (big : 4 ≤ G.slope)
    (p : 0 < x) (l : ¬ Occurs a x) (r : ¬ Occurs a (x+1)) :
    Occurs a (x+3) := by
  have := t_slope
  by_contra no
  rcases h.two_colors t_rule q p l r with ⟨u,v⟩|⟨v,u⟩ <;>
    rcases h.cover t_rule q (by omega) no with f|g
  · exact t_rule.excludes h.inc u (by omega) (by omega) (by omega) f
  · exact q.excludes h.inc v (by omega) (by omega) (by omega) g
  · exact t_rule.excludes h.inc u (by omega) (by omega) (by omega) f
  exact q.excludes h.inc v (by omega) (by omega) (by omega) g

theorem local_T (h : Run T G a) (q : Rule G) (big : 4 ≤ G.slope)
    (v : Output T a (4*m+1)) :
    3 ≤ m ∧ Output T a (4*m+7) ∧
    ∀ y, 4*m-7 ≤ y → y ≤ 4*m+10 → Output T a y → y = 4*m+1 ∨ y = 4*m+7 := by
  obtain ⟨j,ej⟩ := v
  rw [valT] at ej
  have p := h.pos j
  have lt := h.inc (show j < j+1 by omega)
  have le := h.gap_three t_rule q (by rw [t_slope]; decide) (by omega) j
  have first : a j = m-2 := by omega
  have last : a (j+1) = m+1 := by omega
  have next : Occurs a (m+1+1) := by
    rw [show m+1+1 = m-1+3 by omega]
    exact following h q big (by omega) (h.between (i := j) (by omega) (by omega))
      (h.between (i := j) (by omega) (by omega))
  obtain ⟨k,e,f⟩ := h.consecutive (show Duo a (m+1) from ⟨⟨j+1,last⟩,next⟩)
  have out : Output T a (4*m+7) := ⟨k,by rw [valT]; omega⟩
  refine ⟨by omega,out,?_⟩
  rintro y low high ⟨i,eq⟩
  have ord := h.inc (show i < i+1 by omega)
  rcases lt_trichotomy i j with u|u|u
  · have := h.inc.monotone (show i+1 ≤ j from u)
    rw [valT] at eq
    omega
  · subst i; rw [valT] at eq; omega
  right
  have hlt := h.inc.monotone (show j+1 ≤ i from u)
  have lo : 4*m+7 ≤ y := by rw [valT] at eq; omega
  by_contra ne
  have := t_slope
  exact t_rule.excludes h.inc out ne (by omega) (by omega) ⟨i,eq⟩

theorem window_core (h : Run T G a) (q : Rule G) (big : 8 ≤ G.slope)
    (mul : ∀ z, Output G a z → ∃ m, z = 4*m)
    (no_next : ∀ m, Output G a (4*m) → Output T a (4*m+1) → ¬ Output G a (4*m+8))
    (pos : 2 < b) (even : b%2 = 0)
    (l : ¬ Occurs a (b-2)) (r : ¬ Occurs a (b-1)) : Window a b := by
  have rr : ¬ Occurs a (b-2+1) := by rwa [show b-2+1 = b-1 by omega]
  rcases h.two_colors t_rule q (by omega) l rr with ⟨_,v⟩|⟨u,v⟩
  · obtain ⟨i,e⟩ := mul _ v
    omega
  obtain ⟨m,eq⟩ := mul _ u
  rw [eq] at u v
  obtain ⟨pm,o,localT⟩ := local_T h q (by omega) v
  refine ⟨by omega,by omega,?_⟩
  intro y lo hi
  constructor
  · intro miss
    rcases h.cover t_rule q (by omega) miss with f|g
    · have := localT y (by omega) (by omega) f
      omega
    obtain ⟨i,ei⟩ := mul _ g
    by_cases e : y = 4*m
    · omega
    by_cases near : y < 4*m+8
    · exact (q.excludes h.inc u e (by omega) (by omega) g).elim
    rw [show y=4*m+8 by omega] at g
    exact (no_next m u v g).elim
  rintro (e|e|e)
  · rwa [e]
  · rwa [e]
  rw [show y = 4*m+7 by omega]
  exact h.omit t_rule.forward o

theorem windowTU (h : Run T U a) (pos : 2 < b) (even : b%2 = 0)
    (l : ¬ Occurs a (b-2)) (r : ¬ Occurs a (b-1)) : Window a b := by
  refine window_core h u_rule u_slope.ge ?_ ?_ pos even l r
  · rintro z ⟨i,ei⟩
    exact ⟨_,ei.symm.trans (valU a i)⟩
  intro m u v g
  rw [show 4*m+8=4*(m+2) by omega] at g
  obtain ⟨_,left,right⟩ := t_holes h v
  exact no_next_sum h left right (u_sum.mp u) (u_sum.mp g)

theorem even_gap (h : Run T U a) (i : ℕ) (gap : a (i+1)-a i = 3)
    (even : a (i+1)%2 = 0) : Window a (a (i+1)) := by
  have := h.pos i
  exact windowTU h (by omega) even
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))

theorem wide_window (h : Run T G a) (q : Rule G) (big : 8 < G.slope)
    (mul : ∀ z, Output G a z → ∃ m, z = 4*m)
    (i : ℕ) (gap : a (i+1)-a i = 3) (even : a (i+1)%2 = 0) : Window a (a (i+1)) := by
  have := h.pos i
  refine window_core h q big.le mul ?_ (by omega) even
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
  intro m u _
  exact q.excludes h.inc u (by omega) (by omega) (by omega)

end Greedy.ShortGaps

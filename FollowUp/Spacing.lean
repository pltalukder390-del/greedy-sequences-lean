module

public import FollowUp.Ends

/-!
# Short gaps from separation of completed outputs

Each nonnegative rule has its own output list. Its spacing is at least
its coefficient sum, regardless of the other rules used in the run.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Several

structure Rule (F : Form) : Prop where
  wide : 0 < F.d
  nonnegative : ∀ j < F.d, 0 ≤ F.c j
  last : 0 < F.last
  large : 2 ≤ F.slope

variable {F G : Form} {a : ℕ → ℤ} {x y : ℤ} {i j : ℕ}

theorem Rule.forward (p : Rule F) : Forward F := by
  refine ⟨p.wide,?_⟩
  intro a pos k z hz
  have first := sum_le_sum (s := range F.d) fun i hi =>
    mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ a (k+i) from pos _)
      (p.nonnegative i (mem_range.mp hi))
  simp only [mul_one] at first
  have last := mul_nonneg (show 0 ≤ F.last-1 by have := p.last; omega)
    (show 0 ≤ z-1 by omega)
  have big := p.large
  unfold Form.slope at big
  unfold Form.trial
  linarith

theorem weights_rule {u v : ℕ} {hv : 0 < v} (big : 2 ≤ u+v) : Rule (weights u v hv) :=
  ⟨Nat.zero_lt_one,fun _ _ => Int.natCast_nonneg _,by change (0:ℤ) < v; omega,
    by rw [weights_slope]; omega⟩

theorem Rule.separated (p : Rule F) (inc : StrictMono a) (lt : i < j) :
    F.value a i + F.slope ≤ F.value a j := by
  have more (u : ℕ) : a (i+u)+1 ≤ a (j+u) := inc (by omega)
  have su := sum_le_sum (s := range F.d) fun u hu =>
    mul_le_mul_of_nonneg_left (more u) (p.nonnegative u (mem_range.mp hu))
  have last := mul_le_mul_of_nonneg_left (more F.d) p.last.le
  simp only [mul_add,mul_one,sum_add_distrib] at su last
  unfold Form.value Form.trial Form.slope
  linarith

theorem Rule.ordered (p : Rule F) (inc : StrictMono a) : StrictMono (F.value a) := by
  intro i j lt
  have := p.separated inc lt
  have := p.large
  omega

theorem Rule.distance (p : Rule F) (inc : StrictMono a)
    (u : Output F a x) (v : Output F a y) (lt : x < y) : x + F.slope ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact p.separated inc ((p.ordered inc).lt_iff_lt.mp lt)

theorem Rule.excludes (p : Rule F) (inc : StrictMono a) (u : Output F a x)
    (ne : y ≠ x) (lo : x-F.slope < y) (hi : y < x+F.slope) : ¬ Output F a y := by
  intro v
  rcases lt_or_gt_of_ne ne with l|l
  · have := p.distance inc v u l; omega
  have := p.distance inc u v l
  omega

theorem Run.cover (h : Run F G a) (p : Rule F) (q : Rule G)
    (lo : 0 < x) (no : ¬ Occurs a x) : Output F a x ∨ Output G a x :=
  (h.hole p.forward q.forward lo).mp no

theorem Run.two_colors (h : Run F G a) (p : Rule F) (q : Rule G)
    (pos : 0 < x) (u : ¬ Occurs a x) (v : ¬ Occurs a (x+1)) :
    (Output F a x ∧ Output G a (x+1)) ∨ (Output G a x ∧ Output F a (x+1)) := by
  rcases h.cover p q pos u with f|g
  · exact Or.inl ⟨f,(h.cover p q (by omega) v).resolve_left
      (p.excludes h.inc f (by omega) (by have := p.large; omega) (by have := p.large; omega))⟩
  exact Or.inr ⟨g,(h.cover p q (by omega) v).resolve_right
    (q.excludes h.inc g (by omega) (by have := q.large; omega) (by have := q.large; omega))⟩

/-- With a second coefficient sum at least three, the only possible
source pattern for three consecutive holes is F,G,F. -/
theorem Run.triple (h : Run F G a) (p : Rule F) (q : Rule G)
    (big : 3 ≤ G.slope) (pos : 0 < x)
    (u : ¬ Occurs a x) (v : ¬ Occurs a (x+1)) (w : ¬ Occurs a (x+2)) :
    Output F a x ∧ Output G a (x+1) ∧ Output F a (x+2) := by
  have := p.large
  rcases h.two_colors p q pos u v with ⟨f,g⟩|⟨g,f⟩
  · exact ⟨f,g,(h.cover p q (by omega) w).resolve_right
      (q.excludes h.inc g (by omega) (by omega) (by omega))⟩
  rcases h.cover p q (by omega) w with ff|gg
  · exact (p.excludes h.inc f (by omega) (by omega) (by omega) ff).elim
  exact (q.excludes h.inc g (by omega) (by omega) (by omega) gg).elim

theorem Run.gap_three (h : Run F G a) (p : Rule F) (q : Rule G)
    (s : 3 ≤ F.slope) (t : 3 ≤ G.slope) (i : ℕ) : a (i+1)-a i ≤ 3 := by
  by_contra! bad
  have := h.pos i
  obtain ⟨u,_,w⟩ := h.triple p q t (x := a i+1) (by omega)
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
  exact p.excludes h.inc u (by omega) (by omega) (by omega) w

theorem Run.gap_four (h : Run F G a) (p : Rule F) (q : Rule G)
    (t : 3 ≤ G.slope) (i : ℕ) : a (i+1)-a i ≤ 4 := by
  by_contra! bad
  have := h.pos i
  obtain ⟨u,_,_⟩ := h.triple p q t (x := a i+1) (by omega)
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
  obtain ⟨v,_,_⟩ := h.triple p q t (x := a i+2) (by omega)
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
  have := p.large
  exact p.excludes h.inc u (by omega) (by omega) (by omega) v

end Greedy.Several

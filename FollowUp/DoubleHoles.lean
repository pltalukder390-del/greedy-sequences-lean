module

public import FollowUp.ShortGaps

/-!
# Descent through pairs of holes for (1,3) and (4,4)

Even starts of adjacent holes can be divided by four. The shorter
pair obtained this way obstructs a second sum two units later.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.ShortGaps
open Several

variable {a : ℕ → ℤ} {x m : ℤ}

theorem u_sum : Output U a (4*m) ↔ Output S a m := by
  constructor
  · rintro ⟨i,e⟩
    rw [valU] at e
    exact ⟨i,by omega⟩
  rintro ⟨i,e⟩
  exact ⟨i,by rw [valU,e]⟩

theorem even_start (h : Run T U a) (pos : 0 < x) (even : x%2 = 0)
    (l : ¬ Occurs a x) (r : ¬ Occurs a (x+1)) :
    ∃ m, x = 4*m ∧ Output S a m ∧ Output T a (4*m+1) := by
  rcases h.two_colors t_rule u_rule pos l r with ⟨_,j,ej⟩|⟨⟨j,ej⟩,v⟩
  · rw [valU] at ej; omega
  rw [valU] at ej
  exact ⟨S.value a j,ej.symm,⟨j,rfl⟩,by rwa [ej]⟩

theorem t_pair (h : Run T U a) (o : Output T a (4*m+1)) :
    ∃ j, a j = m-2 ∧ a (j+1) = m+1 := by
  obtain ⟨j,eq⟩ := o
  rw [valT] at eq
  have lt := h.inc (show j < j+1 by omega)
  have le := gapTU h j
  exact ⟨j,by omega,by omega⟩

theorem t_holes (h : Run T U a) (o : Output T a (4*m+1)) :
    3 ≤ m ∧ ¬ Occurs a (m-1) ∧ ¬ Occurs a m := by
  obtain ⟨j,l,r⟩ := t_pair h o
  have := h.pos j
  exact ⟨by omega,h.between (i := j) (by omega) (by omega),
    h.between (i := j) (by omega) (by omega)⟩

theorem descend (h : Run T U a) (pos : 1 < m) (odd : m%2 = 1)
    (l : ¬ Occurs a (m-1)) (r : ¬ Occurs a m) :
    ∃ u, m = 4*u+1 ∧ Output S a u ∧ 3 ≤ u ∧ ¬ Occurs a (u-1) ∧ ¬ Occurs a u := by
  obtain ⟨u,eq,out,o⟩ := even_start h (x := m-1) (by omega) (by omega)
    l (by rwa [sub_add_cancel])
  exact ⟨u,by omega,out,t_holes h o⟩

/-- A sum ending a double hole cannot come from a gap of three. -/
theorem shorter_sum (h : Run T U a) (l : ¬ Occurs a (m-1)) (r : ¬ Occurs a m)
    (i : ℕ) (sum : S.value a i = m) : a (i+1)-a i ≤ 2 := by
  by_contra! bad
  have hi := gapTU h i
  have pos := h.pos i
  rw [valS] at sum
  obtain ⟨u,e,⟨j,t⟩,_,_,_⟩ := descend h (m := m) (by omega) (by omega) l r
  obtain ⟨k,w,_,o⟩ := even_start h (x := 2*u) (by omega) (by omega)
    (h.between (i := i) (by omega) (by omega))
    (h.between (i := i) (by omega) (by omega))
  rw [valS] at t
  have lt := h.inc (show j < j+1 by omega)
  have le := gapTU h j
  exact (t_holes h o).2.1 ⟨j,by omega⟩

/-- At the smaller scale this rules out a second sum two steps later. -/
theorem no_next_sum (h : Run T U a) (l : ¬ Occurs a (m-1)) (r : ¬ Occurs a m)
    (out : Output S a m) : ¬ Output S a (m+2) := by
  intro out'
  obtain ⟨t,eq,_,b,c⟩ := sum_neighbors h.inc out out'
  obtain ⟨j,ej⟩ := out
  rw [valS] at ej
  obtain ⟨u,e,⟨i,f⟩,_,l',r'⟩ := descend h (m := m)
    (by have := h.pos j; have := h.pos (j+1); omega) (by omega) l r
  have small := shorter_sum h l' r' i f
  have lt := h.inc (show i < i+1 by omega)
  have no := h.omit t_rule.forward (show Output T a (T.value a i) from ⟨i,rfl⟩)
  rw [valS] at f
  rw [valT] at no
  rcases (show a i+3*a (i+1)=t ∨ a i+3*a (i+1)=t+1 by omega) with v|v
  · exact no (v.symm ▸ b)
  exact no (v.symm ▸ c)

end Greedy.ShortGaps

module

public import FollowUp.ShortGaps

/-!
# Inverting the two rules for (1,1) and (1,3)

An isolated hole corresponds to a gap of two. Two adjacent holes
correspond to a gap of three. All congruences below are exact.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary
open Several ShortGaps

abbrev Process (a : ℕ → ℤ) := Run S T a

def Isolated (a : ℕ → ℤ) (x : ℤ) : Prop :=
  Occurs a (x-1) ∧ ¬ Occurs a x ∧ Occurs a (x+1)

variable {a : ℕ → ℤ} {x : ℤ}

structure Bounded (F G : Form) (a : ℕ → ℤ) : Prop extends Run F G a where
  gap : ∀ i, a (i+1)-a i ≤ 3

namespace Bounded
variable {F G : Form}

theorem occurs_pos (h : Bounded F G a) (y : Occurs a x) : 0 < x := by
  obtain ⟨i,rfl⟩ := y
  exact h.pos i

theorem pair_two (h : Bounded F G a) : Isolated a x ↔ ∃ j, a j = x-1 ∧ a (j+1) = x+1 := by
  constructor
  · rintro ⟨⟨j,e⟩,no,⟨k,f⟩⟩
    have lt : j < k := h.inc.lt_iff_lt.mp (by omega)
    have le := h.inc.monotone (show j+1 ≤ k from lt)
    have lo := h.inc (show j < j+1 by omega)
    have ne : a (j+1) ≠ x := fun t => no ⟨j+1,t⟩
    exact ⟨j,e,by omega⟩
  rintro ⟨j,l,r⟩
  exact ⟨⟨j,l⟩,h.between (i := j) (by omega) (by omega),⟨j+1,r⟩⟩

theorem pair_three (h : Bounded F G a) (pos : 0 < x) :
    (¬ Occurs a x ∧ ¬ Occurs a (x+1)) ↔ ∃ j, a j = x-1 ∧ a (j+1) = x+2 := by
  constructor
  · rintro ⟨no,no'⟩
    obtain ⟨j,lo,hi⟩ := h.bracket pos
    have ne : a j ≠ x := fun t => no ⟨j,t⟩
    have ne' : a (j+1) ≠ x+1 := fun t => no' ⟨j+1,t⟩
    have := h.gap j
    exact ⟨j,by omega,by omega⟩
  rintro ⟨j,l,r⟩
  exact ⟨h.between (i := j) (by omega) (by omega),
    h.between (i := j) (by omega) (by omega)⟩

theorem S_even (h : Bounded F G a) (x : ℤ) : Output S a (2*x) ↔ Isolated a x := by
  rw [pair_two h]
  constructor
  · rintro ⟨j,e⟩
    rw [valS] at e
    have := h.gap j
    have := h.inc (show j < j+1 by omega)
    exact ⟨j,by omega,by omega⟩
  rintro ⟨j,l,r⟩
  exact ⟨j,by rw [valS]; omega⟩

theorem S_odd (h : Bounded F G a) (pos : 0 < x) :
    Output S a (2*x+1) ↔ (Occurs a x ↔ Occurs a (x+1)) := by
  constructor
  · rintro ⟨j,e⟩
    rw [valS] at e
    have := h.gap j
    have := h.inc (show j < j+1 by omega)
    rcases (show a j=x ∧ a (j+1)=x+1 ∨ a j=x-1 ∧ a (j+1)=x+2 by omega) with
      ⟨l,r⟩|p
    · exact iff_of_true ⟨j,l⟩ ⟨j+1,r⟩
    obtain ⟨l,r⟩ := (pair_three h pos).mpr ⟨j,p⟩
    exact iff_of_false l r
  intro eq
  by_cases yes : Occurs a x
  · obtain ⟨j,l,r⟩ := h.consecutive ⟨yes,eq.mp yes⟩
    exact ⟨j,by rw [valS]; omega⟩
  obtain ⟨j,l,r⟩ := (pair_three h pos).mp ⟨yes,mt eq.mpr yes⟩
  exact ⟨j,by rw [valS]; omega⟩

theorem T_zero (h : Bounded F G a) (x : ℤ) : ¬ Output T a (4*x) := by
  rintro ⟨j,e⟩
  rw [valT] at e
  have := h.gap j
  have := h.inc (show j < j+1 by omega)
  omega

theorem T_one (h : Bounded F G a) (pos : 0 < x) :
    Output T a (4*x+1) ↔ ¬ Occurs a (x-1) ∧ ¬ Occurs a x := by
  constructor
  · rintro ⟨j,e⟩
    rw [valT] at e
    have := h.gap j
    have := h.inc (show j < j+1 by omega)
    exact ⟨h.between (i := j) (by omega) (by omega),
      h.between (i := j) (by omega) (by omega)⟩
  rintro ⟨l,r⟩
  have ne : x ≠ 1 := by rintro rfl; exact r ⟨0,h.first⟩
  obtain ⟨j,u,v⟩ := (pair_three h (show 0 < x-1 by omega)).mp ⟨l,by rwa [sub_add_cancel]⟩
  exact ⟨j,by rw [valT]; omega⟩

theorem T_two (h : Bounded F G a) (x : ℤ) : Output T a (4*x+2) ↔ Isolated a x := by
  rw [pair_two h]
  constructor
  · rintro ⟨j,e⟩
    rw [valT] at e
    have := h.gap j
    have := h.inc (show j < j+1 by omega)
    exact ⟨j,by omega,by omega⟩
  rintro ⟨j,l,r⟩
  exact ⟨j,by rw [valT]; omega⟩

theorem T_three (h : Bounded F G a) (x : ℤ) :
    Output T a (4*x+3) ↔ Occurs a x ∧ Occurs a (x+1) := by
  constructor
  · rintro ⟨j,e⟩
    rw [valT] at e
    have := h.gap j
    have := h.inc (show j < j+1 by omega)
    exact ⟨⟨j,by omega⟩,⟨j+1,by omega⟩⟩
  intro d
  obtain ⟨j,u,v⟩ := h.consecutive d
  exact ⟨j,by rw [valT]; omega⟩

end Bounded

theorem bounded (h : Process a) : Bounded S T a := ⟨h,gapST h⟩

theorem occurs_pos (h : Process a) (y : Occurs a x) : 0 < x :=
  (bounded h).occurs_pos y

theorem pair_two (h : Process a) : Isolated a x ↔ ∃ j, a j = x-1 ∧ a (j+1) = x+1 :=
  (bounded h).pair_two

theorem pair_three (h : Process a) (pos : 0 < x) :
    (¬ Occurs a x ∧ ¬ Occurs a (x+1)) ↔ ∃ j, a j = x-1 ∧ a (j+1) = x+2 :=
  (bounded h).pair_three pos

theorem S_even (h : Process a) (x : ℤ) : Output S a (2*x) ↔ Isolated a x :=
  (bounded h).S_even x

theorem S_odd (h : Process a) (pos : 0 < x) :
    Output S a (2*x+1) ↔ (Occurs a x ↔ Occurs a (x+1)) :=
  (bounded h).S_odd pos

theorem T_zero (h : Process a) (x : ℤ) : ¬ Output T a (4*x) :=
  (bounded h).T_zero x

theorem T_one (h : Process a) (pos : 0 < x) :
    Output T a (4*x+1) ↔ ¬ Occurs a (x-1) ∧ ¬ Occurs a x :=
  (bounded h).T_one pos

theorem T_two (h : Process a) (x : ℤ) : Output T a (4*x+2) ↔ Isolated a x :=
  (bounded h).T_two x

theorem T_three (h : Process a) (x : ℤ) :
    Output T a (4*x+3) ↔ Occurs a x ∧ Occurs a (x+1) :=
  (bounded h).T_three x

theorem miss (h : Process a) (hx : 0 < x) :
    ¬ Occurs a x ↔ Output S a x ∨ Output T a x :=
  h.hole s_rule.forward t_rule.forward hx

theorem miss_four (h : Process a) (p : 0 < x) :
    ¬ Occurs a (4*x) ↔ Isolated a (2*x) := by
  rw [miss h (by omega),or_iff_left (T_zero h x),show 4*x=2*(2*x) by omega,S_even h]

theorem miss_two (h : Process a) (p : 0 ≤ x) :
    ¬ Occurs a (4*x+2) ↔ Isolated a (2*x+1) ∨ Isolated a x := by
  rw [miss h (by omega),T_two h,show 4*x+2=2*(2*x+1) by omega,S_even h]

end Greedy.Binary

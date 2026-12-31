module

public import FollowUp.SaturationConverse

/-!
# All critical two-entry families, and asymmetric triples of coefficients
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def Short (F : Form) : Prop :=
  F.d = 1 ∨ (F.d = 2 ∧ F.c 0 ≠ F.last)

variable {F : Form} {L : List Form} {M : ℤ}

theorem misses_zero (p : Positive F) (t : Short F) : ¬ Class F 0 := by
  have a := p.first
  have c := p.last
  unfold Class
  rw [zero_sub,Int.dvd_neg]
  rcases t with e|⟨e,ne⟩
  · have s : F.slope = F.c 0+F.last := by simp [Form.slope,e]
    have v : offset F = F.last := by simp [offset,Form.value,Form.trial,e]
    intro d
    have := Int.le_of_dvd (show 0 < offset F by omega) d
    omega
  have b := p.nonneg 1 (by omega)
  have s : F.slope = F.c 0+F.c 1+F.last := by simp [Form.slope,e,sum_range_succ]
  have v : offset F = F.c 1+2*F.last := by
    simp [offset,Form.value,Form.trial,e,sum_range_succ]
    ring
  intro d
  rcases lt_or_gt_of_ne ne with l|r
  · have := Int.le_of_dvd (show 0 < offset F-F.slope by omega) (dvd_sub d (dvd_refl _))
    omega
  have := Int.le_of_dvd (show 0 < offset F by omega) d
  omega

theorem Critical.improper (c : Critical L M) (t : ∀ F ∈ L, Short F) : ¬ Complete L := by
  intro h
  obtain ⟨F,f,u⟩ := h 0
  exact misses_zero (c.rules F f).1 (t F f) u

theorem Critical.small (c : Critical L M) (f : F ∈ L) : F.slope ≤ M :=
  Int.le_of_dvd c.pos (c.rules F f).2

theorem Critical.dense_bound (c : Critical L M)
    (dense : ∀ F ∈ L, ∀ j < F.d, 0 < F.c j) : Spans L M (2*M) := by
  refine ⟨by have := c.pos; omega,?_⟩
  intro F f
  have := c.small f
  exact ⟨by omega,1,bridge_one (dense F f),by norm_num; omega⟩

theorem Critical.two_entry (c : Critical L M) (t : ∀ F ∈ L, F.d = 1) :
    ∃! a, Generates {F | F ∈ L} a ∧ ∀ i, a (i+1)-a i ≤ 2*M := by
  refine c.bounded (c.dense_bound ?_) (c.improper fun F f => .inl (t F f))
  intro F f j hj
  have := t F f
  rw [show j = 0 by omega]
  exact (c.rules F f).1.first

theorem Critical.short_bound (c : Critical L M) (t : ∀ F ∈ L, Short F) :
    Spans L M (3*M) := by
  refine ⟨by have := c.pos; omega,?_⟩
  intro F f
  have l := c.small f
  have p := (c.rules F f).1
  have u := p.large
  refine ⟨by omega,F.d,bridge_all p,?_⟩
  rcases t F f with e|⟨e,_⟩ <;> rw [e] <;> norm_num <;> omega

theorem Critical.short (c : Critical L M) (t : ∀ F ∈ L, Short F) :
    ∃! a, Generates {F | F ∈ L} a ∧ ∀ i, a (i+1)-a i ≤ 3*M :=
  c.bounded (c.short_bound t) (c.improper t)

end Greedy.Saturation

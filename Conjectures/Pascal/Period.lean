module

public import Conjectures.Pascal.Realize
public import Conjectures.Greedy.ExactPeriod

/-!
# From the periodic set to the least gap period

The first tile has exactly L occupied positions. A translation by the
span therefore advances the index by L. Inside this tile the gap H+1
occurs only at its very end, which makes any gap period a multiple of L.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Pascal.Grid

variable {P : Grid} {a : ℕ → ℤ}

theorem length_pos (P : Grid) : 0 < P.points.card := card_pos.mpr ⟨0,P.zero_mem⟩

theorem first_shift (h : P.form.Run a) : a P.points.card = P.span+1 := by
  have hon : P.On P.span := ⟨1,by decide,0,P.zero_mem,by ring⟩
  obtain ⟨l,hl⟩ := (occurs_iff h P.span).mpr hon
  have he : (range l).image (fun i => a i-1) = P.points := by
    ext z
    rw [mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hb := h.inc (mem_range.mp hi)
      have hp := h.pos i
      exact (on_initial (by have := P.H_pos; omega) (by omega)).mp
        ((past_all h i).selected i le_rfl)
    · intro hz
      have := points_bounds hz
      have := P.H_pos
      have hh := (on_initial (P := P) (x := z) (by omega) (by omega)).mpr hz
      obtain ⟨i,hi⟩ := (occurs_iff h _).mpr hh
      exact ⟨i,mem_range.mpr (h.inc.lt_iff_lt.mp (by omega)),by omega⟩
  have hcard : P.points.card = l := by
    rw [← he,card_image_of_injective,card_range]
    intro i j hij
    exact h.inc.injective (sub_left_inj.mp hij)
  rw [hcard,hl]

theorem shift (h : P.form.Run a) (i : ℕ) :
    a (i+P.points.card) = a i+P.span := by
  let L := P.points.card
  induction i with
  | zero =>
    have h0 : a 0 = 1 := h.init 0 (by change 0 < 1; decide)
    rw [zero_add,first_shift h,h0,add_comm]
  | succ i ih =>
    change a (i+L) = a i+P.span at ih
    rw [show i+1+P.points.card = i+L+1 by unfold L; omega]
    have h1 := h.inc (show i < i+1 by omega)
    have h2 := h.inc (show i+L < i+L+1 by omega)
    have h3 := h.pos i
    have h4 := (past_all h (i+1)).selected (i+1) le_rfl
    have h5 := (past_all h (i+L+1)).selected (i+L+1) le_rfl
    obtain ⟨j,hj⟩ := (occurs_iff h _).mpr ((on_add (by omega)).mpr h4)
    have hj' : i+L < j := h.inc.lt_iff_lt.mp (by omega)
    have hu := h.inc.monotone (show i+L+1 ≤ j by omega)
    let y := a (i+L+1)-1-P.span
    have hy : P.On y := by
      apply (on_add (by unfold y; omega : 0 ≤ y)).mp
      simpa only [y,sub_add_cancel] using h5
    obtain ⟨k,hk⟩ := (occurs_iff h _).mpr hy
    unfold y at hk
    have hk' : i < k := h.inc.lt_iff_lt.mp (by omega)
    have hl := h.inc.monotone (show i+1 ≤ k by omega)
    omega

theorem repeats (h : P.form.Run a) (i : ℕ) :
    a (i+P.points.card+1)-a (i+P.points.card) = a (i+1)-a i := by
  rw [show i+P.points.card+1 = i+1+P.points.card by omega,shift h,shift h]
  omega

theorem max_gap_iff (h : P.form.Run a) {i : ℕ} (hi : i < P.points.card) :
    a (i+1)-a i = P.H+1 ↔ i+1 = P.points.card := by
  have hp := h.pos i
  have hl := h.inc hi
  have he := first_shift h
  have ha := (past_all h i).selected i le_rfl
  have hx : a i-1 ∈ P.points := (on_initial (by have := P.H_pos; omega) (by omega)).mp ha
  obtain ⟨g,hg⟩ := step hx
  have hgap := actual_gap h (past_all h i) (m := 0) le_rfl hx (by ring) hg
  rw [hgap,hg.last,← h.inc.injective.eq_iff]
  omega

theorem period_dvd (h : P.form.Run a) (l : ℕ)
    (hl : ∀ i, a (i+l+1)-a (i+l) = a (i+1)-a i) :
    P.points.card ∣ l := by
  exact divides_of_marker P.length_pos (repeats h) (fun _ hi => max_gap_iff h hi) l hl

end Greedy.Pascal.Grid

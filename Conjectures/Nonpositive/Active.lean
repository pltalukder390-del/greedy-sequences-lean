module

public import Conjectures.Unit.Active
public import Conjectures.Greedy.Survival

/-!
# Nonpositive coefficient sum: only a bounded number of old future outputs

If S ≤ 0 and an old output lies beyond the current value p, its span
multiplied by C is larger than p. The total range of the weighted
potential C U over old windows is bounded by C d p.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ} {i k : ℕ}

theorem Path.nonpos_active (h : F.Path a) (hs : F.slope ≤ 0) (hk : k+F.d = i+1) :
    ((F.active a k (a i)).card : ℤ) ≤ F.cost * F.d + 1 := by
  let C := F.cost
  let d : ℤ := F.d
  let p := a i
  let U := potential F.d a
  have hp : 0 < p := h.pos _
  have hc : 0 ≤ C := F.cost_nonneg
  have hd : 0 ≤ d := Int.natCast_nonneg _
  have bound : (((F.active a k p).card : ℤ)-1)*p ≤ C*d*p := by
    apply packing _ (fun j => C * U j) _ _ hp.le (by positivity)
    · intro j hj l _ hlt
      have hi := (mem_filter.mp hj).2
      have he := (abs_le.mp (value_error (F := F) h.inc j)).2
      have hn := mul_nonpos_of_nonpos_of_nonneg hs (h.pos j).le
      have hu : U (j+1) ≤ U l := potential_mono h.inc F.d (by omega)
      rw [← mul_sub]
      have hspan : a (j+F.d)-a j ≤ U l-U j := by
        rw [← potential_step]
        unfold U at *
        omega
      exact le_trans (by unfold C; omega) (mul_le_mul_of_nonneg_left hspan hc)
    · intro j _ l hl
      have hi := mem_range.mp (mem_filter.mp hl).1
      have hb : U l-U j ≤ d*p := by
        unfold U potential
        rw [← sum_sub_distrib]
        have le : (∑ t ∈ range F.d, (a (l+t)-a (j+t))) ≤ ∑ _t ∈ range F.d, p := by
          refine sum_le_sum (fun t ht => ?_)
          have := mem_range.mp ht
          have := h.inc.monotone (show l+t ≤ i by omega)
          have := h.pos (j+t)
          unfold p
          omega
        simpa [d] using le
      rw [← mul_sub,mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hc
  have := le_of_mul_le_mul_right bound hp
  unfold C d p at *
  omega

theorem Path.nonpos_free (h : F.Path a) (hs : F.slope ≤ 0) (hk : k+F.d = i+1) :
    ∃ x : ℤ, a i < x ∧ x ≤ a i + (F.cost * F.d + 2) ∧ ∀ j < k, F.value a j ≠ x := by
  let old := F.active a k (a i)
  let stop := a i + (F.cost * F.d + 2)
  by_contra! bad
  have cover : Ioc (a i) stop ⊆ old.image (F.value a) := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
    obtain ⟨j,hj,he⟩ := bad x lo hi
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,he.symm ▸ lo⟩,he⟩
  have ht : (Ioc (a i) stop).card ≤ old.card := (card_le_card cover).trans card_image_le
  rw [Int.card_Ioc] at ht
  have := h.nonpos_active hs hk
  unfold old stop at *
  omega

theorem width_le_cutoff (F : Form) {B : ℤ} (hb : 0 ≤ B) :
    F.cost * F.d + 2 ≤ F.cutoff B + 1 := by
  have hc := F.cost_nonneg
  have hd : 0 ≤ (F.d:ℤ) := Int.natCast_nonneg _
  have hh : (F.d:ℤ) ≤ F.budget B := by
    unfold budget
    have h0 : 0 ≤ (F.d:ℤ)*((2*F.cost+1) * (F.d*B)) := by positivity
    linarith
  have hq := mul_le_mul_of_nonneg_left hh hc
  have hq' := mul_nonneg hc hd
  unfold cutoff
  linarith

end Greedy.Form

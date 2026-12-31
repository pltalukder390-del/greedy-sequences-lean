module

public import FollowUp.DefectBound

/-!
# The linear input detects every overlap of the prescribed residue classes
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {F G : Form} {L : List Form} {M x y z : ℤ}

theorem line_class (out : Output F initialLine z) : Class F z := by
  obtain ⟨k,rfl⟩ := out
  exact ⟨(k:ℤ)+1,by rw [line_value]; omega⟩

theorem line_block (p : Positive F) (large : offset F < x) :
    (sites F initialLine x (x+F.slope)).card = 1 := by
  have s := p.large
  obtain ⟨z,l,r,d⟩ := period_shift (show 0 < F.slope by omega) x (offset F)
  have v : Class F z := by
    unfold Class
    rw [← neg_sub]
    exact dvd_neg.mpr d
  have m : z ∈ sites F initialLine x (x+F.slope) :=
    site_iff.mpr ⟨l,r,line_output p (by omega) v⟩
  exact le_antisymm (single p line_inc x) (card_pos.mpr ⟨z,m⟩)

theorem line_blocks (p : Positive F) (large : offset F < x) (q : ℕ) :
    (sites F initialLine x (x+q*F.slope)).card = q := by
  induction q with
  | zero => simp [sites]
  | succ q ih =>
    have s := p.large
    have b : 0 ≤ (q:ℤ)*F.slope := mul_nonneg (by omega) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,
      split_count F initialLine (t := x+q*F.slope) (by omega) (by omega),
      line_block p (by omega),ih]

theorem line_portion (m : 0 < M) (p : Positive F) (d : F.slope ∣ M)
    (large : offset F < x) : (sites F initialLine x (x+M)).card = portion M F := by
  have h := line_blocks p large (portion M F)
  rwa [portion_mul m p d] at h

theorem line_short (c : Critical L M) (h : ¬Complete L) (x : ℤ) :
    (allSites L initialLine x (x+M)).card < load M L := by
  by_contra! bad
  have sub : Ico x (x+M) ⊆ allSites L initialLine x (x+M) := by
    have e : allSites L initialLine x (x+M) = Ico x (x+M) := by
      apply eq_of_subset_of_card_le
      · intro z v
        obtain ⟨l,r,_⟩ := all_iff.mp v
        exact mem_Ico.mpr ⟨l,r⟩
      rwa [Int.card_Ico,add_sub_cancel_left,← c.total]
    exact e.ge
  apply h
  intro z
  obtain ⟨t,l,r,d⟩ := period_shift c.pos x z
  obtain ⟨_,_,F,f,v⟩ := all_iff.mp (sub (mem_Ico.mpr ⟨l,r⟩))
  refine ⟨F,f,(line_class v).shift (c.rules F f).2 ?_⟩
  rw [← neg_sub]
  exact dvd_neg.mpr d

end Greedy.Defect

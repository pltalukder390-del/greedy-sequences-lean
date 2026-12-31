module

public import FollowUp.BandGreedy

/-!
# A cut can be crossed at most k−1 ways

A block meeting both sides is specified by the number of points it
takes on each side. Its left part must be a suffix and its right part
a prefix. This counting argument concerns the final retained set.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def Crosses (W : Finset ℕ) (c : ℕ) : Prop :=
  (∃ x ∈ W, x < c) ∧ ∃ y ∈ W, c ≤ y

def leftPart (W : Finset ℕ) (c : ℕ) : Finset ℕ := W.filter (· < c)
def rightPart (W : Finset ℕ) (c : ℕ) : Finset ℕ := W.filter (fun x => ¬x < c)

theorem parts_card (W : Finset ℕ) (c : ℕ) :
    (leftPart W c).card + (rightPart W c).card = W.card :=
  card_filter_add_card_filter_not (fun x => x < c)

theorem parts_join (W : Finset ℕ) (c : ℕ) : leftPart W c ∪ rightPart W c = W :=
  filter_union_filter_not_eq (fun x => x < c) W

theorem Crosses.index {W : Finset ℕ} {c : ℕ} (h : Crosses W c) :
    (leftPart W c).card ∈ Ico 1 W.card := by
  obtain ⟨⟨x,hx,l⟩,y,hy,r⟩ := h
  have p : 0 < (leftPart W c).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,l⟩⟩
  have q : 0 < (rightPart W c).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,not_lt.mpr r⟩⟩
  have := parts_card W c
  rw [mem_Ico]
  omega

theorem comparable_equal {X Y : Finset ℕ} (h : X.card = Y.card)
    (p : ∀ x ∈ X, ∀ y ∈ Y, x ∈ Y ∨ y ∈ X) : X = Y := by
  by_cases sub : X ⊆ Y
  · exact eq_of_subset_of_card_le sub h.ge
  obtain ⟨x,hx,hne⟩ := not_subset.mp sub
  exact (eq_of_subset_of_card_le (fun y hy => (p x hx y hy).resolve_left hne) h.le).symm

theorem Block.crossing_unique {A W V : Finset ℕ} {c : ℕ}
    (hw : Block A W) (hv : Block A V) (cw : Crosses W c) (cv : Crosses V c)
    (size : W.card = V.card) (eq : (leftPart W c).card = (leftPart V c).card) :
    W = V := by
  obtain ⟨⟨x,hx,xl⟩,y,hy,yr⟩ := cw
  obtain ⟨⟨u,hu,ul⟩,v,hv',vr⟩ := cv
  have le : leftPart W c = leftPart V c := by
    apply comparable_equal eq
    intro a ha b hb
    obtain ⟨h₁,l₁⟩ := mem_filter.mp ha
    obtain ⟨h₂,l₂⟩ := mem_filter.mp hb
    rcases le_total a b with e|e
    · exact Or.inr (mem_filter.mpr ⟨hw.convex a h₁ y hy b (hv.sub h₂) e (by omega),l₂⟩)
    exact Or.inl (mem_filter.mpr ⟨hv.convex b h₂ v hv' a (hw.sub h₁) e (by omega),l₁⟩)
  have ri : rightPart W c = rightPart V c := by
    apply comparable_equal (by have := parts_card W c;have := parts_card V c;omega)
    intro a ha b hb
    obtain ⟨h₁,r₁⟩ := mem_filter.mp ha
    obtain ⟨h₂,r₂⟩ := mem_filter.mp hb
    rcases le_total a b with e|e
    · exact Or.inl (mem_filter.mpr ⟨hv.convex u hu b h₂ a (hw.sub h₁) (by omega) e,r₁⟩)
    exact Or.inr (mem_filter.mpr ⟨hw.convex x hx a h₁ b (hv.sub h₂) (by omega) e,r₂⟩)
  calc
    W = _ := (parts_join W c).symm
    _ = V := by rw [le,ri,parts_join]

noncomputable def crossingBlocks (A : Finset ℕ) (c k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact A.powerset.filter (fun W => Block A W ∧ Crosses W c ∧ W.card = k)

theorem mem_crossing {A W : Finset ℕ} {c k : ℕ} : W ∈ crossingBlocks A c k ↔
    Block A W ∧ Crosses W c ∧ W.card = k := by
  classical
  rw [crossingBlocks,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.sub,h⟩⟩

noncomputable def across (A : Finset ℕ) (c k : ℕ) : Finset ℕ :=
  (crossingBlocks A c k).image total

theorem across_has {A W : Finset ℕ} {c k : ℕ} (h : Block A W) (hc : Crosses W c)
    (hk : W.card = k) : total W ∈ across A c k :=
  mem_image.mpr ⟨W,mem_crossing.mpr ⟨h,hc,hk⟩,rfl⟩

theorem across_bound (A : Finset ℕ) (c k : ℕ) : (across A c k).card ≤ k-1 := by
  unfold across
  refine le_trans card_image_le ?_
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun W => (leftPart W c).card)
  · intro W hW
    obtain ⟨_,cross,sz⟩ := mem_crossing.mp hW
    rw [← sz]
    exact cross.index
  intro W hW V hV e
  obtain ⟨hw,cw,sw⟩ := mem_crossing.mp hW
  obtain ⟨hv,cv,sv⟩ := mem_crossing.mp hV
  exact hw.crossing_unique hv cw cv (sw.trans sv.symm) e

end Greedy.Bands

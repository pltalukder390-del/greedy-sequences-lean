module

public import FollowUp.SaturationCollision

/-!
# Vacant windows and the end correction for a separated set of marks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

/-- Start positions for which the length-s window is contained in the
interval but has no mark from this rule. -/
noncomputable def vacant (F : Form) (a : ℕ → ℤ) (x y : ℤ) : Finset ℤ := by
  classical
  exact (Ico x (y-F.slope+1)).filter (fun t => ¬ ∃ z, t ≤ z ∧ z < t+F.slope ∧ Output F a z)

def starts (s z : ℤ) : Finset ℤ := Ico (z-s+1) (z+1)

variable {F : Form} {a : ℕ → ℤ} {x y z s t : ℤ}

theorem vacant_iff :
    t ∈ vacant F a x y ↔ x ≤ t ∧ t+F.slope ≤ y ∧
      ¬ ∃ z, t ≤ z ∧ z < t+F.slope ∧ Output F a z := by
  classical
  rw [vacant,mem_filter,mem_Ico,and_assoc]
  exact and_congr_right' (and_congr_left' (by omega))

theorem starts_iff : t ∈ starts s z ↔ t ≤ z ∧ z < t+s := by
  rw [starts,mem_Ico]
  omega

theorem card_starts (z : ℤ) : (starts s z).card = s.toNat := by
  rw [starts,Int.card_Ico]
  congr 1
  omega

theorem distinct_starts (p : Positive F) (inc : StrictMono a) (x y : ℤ) :
    (sites F a x y : Set ℤ).PairwiseDisjoint (starts F.slope) := by
  intro u hu v hv ne
  refine disjoint_left.mpr ?_
  intro t tu tv
  obtain ⟨l,r⟩ := starts_iff.mp tu
  obtain ⟨b,c⟩ := starts_iff.mp tv
  have m := (site_iff.mp hu).2.2
  have n := (site_iff.mp hv).2.2
  rcases lt_or_gt_of_ne ne with h|h
  · have := separation p inc m n h; omega
  have := separation p inc n m h
  omega

theorem outside (F : Form) (a : ℕ → ℤ) (x y : ℤ) :
    Disjoint (vacant F a x y) ((sites F a x y).biUnion (starts F.slope)) := by
  rw [disjoint_left]
  intro t u v
  obtain ⟨z,m,g⟩ := mem_biUnion.mp v
  obtain ⟨l,r⟩ := starts_iff.mp g
  exact (vacant_iff.mp u).2.2 ⟨z,l,r,(site_iff.mp m).2.2⟩

theorem window_budget (p : Positive F) (inc : StrictMono a) (l : x ≤ y) :
    ((vacant F a x y).card:ℤ) + (sites F a x y).card*F.slope ≤ y-x+F.slope-1 := by
  have s := p.large
  have sub : vacant F a x y ∪ (sites F a x y).biUnion (starts F.slope)
      ⊆ Ico (x-F.slope+1) y := by
    intro t h
    rw [mem_Ico]
    rcases mem_union.mp h with v|m
    · obtain ⟨a,b,_⟩ := vacant_iff.mp v
      omega
    obtain ⟨z,u,g⟩ := mem_biUnion.mp m
    obtain ⟨lo,r,_⟩ := site_iff.mp u
    obtain ⟨b,c⟩ := starts_iff.mp g
    omega
  have e := card_le_card sub
  rw [card_union_of_disjoint (outside _ _ _ _),card_biUnion (distinct_starts p inc x y),
    Int.card_Ico] at e
  simp only [card_starts,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  have t := Int.ofNat_le.mpr e
  rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)] at t
  omega

end Greedy.Defect

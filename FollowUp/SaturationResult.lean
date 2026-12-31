module

public import FollowUp.SaturationCatalogue
public import FollowUp.SaturationWitness

/-!
# The exact common maximum for all nineteen critical rows
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

/-- Minimal bound common to all nineteen infinite sequences. -/
theorem exact_nine :
    IsLeast {B : ℤ | ∀ e ∈ cases19, ∀ a, Generates {F | F ∈ e.2} a →
      ∀ i, a (i+1)-a i ≤ B} 9 := by
  constructor
  · intro e m a r i
    obtain ⟨M,v⟩ := all_verified e m
    exact v.2.gap (fun F f => (v.1.rules F f).1) r i
  intro B b
  have r := terms_valid (L := case691) (fun F f => (verified691.1.rules F f).1)
  obtain ⟨l,u⟩ := jump691 r
  have h := b (691,case691) row691 _ r 6879
  change terms case691 6880 - terms case691 6879 ≤ B at h
  omega

theorem sharp_four :
    IsLeast {B : ℤ | ∀ (P Q R T : Form), Four P Q R T → ∀ a,
      Generates {F | F ∈ [P,Q,R,T]} a → ∀ i, a (i+1)-a i ≤ B} 9 := by
  constructor
  · intro P Q R T h a r i
    exact h.uniform.gap h.pos r i
  intro B b
  have h : Four (three 1 0 2) (three 1 1 2) (three 3 0 1) (two 2 4) := by
    refine ⟨three_pos _ _ _ _ (by decide),three_pos _ _ _ _ (by decide),
      three_pos _ _ _ _ (by decide),two_pos _ _ _ (by decide),?_,?_,?_,?_⟩ <;> decide +kernel
  have r := terms_valid (L := case691) h.pos
  obtain ⟨l,u⟩ := jump691 r
  have le := b _ _ _ _ h _ r 6879
  change terms case691 6880 - terms case691 6879 ≤ B at le
  omega

theorem omitted_class {L : List Form} {M t : ℤ} (c : Critical L M)
    (miss : Missing L t) :
    ∃! a, Generates {F | F ∈ L} a ∧ ∀ i, a (i+1)-a i ≤ limit M L :=
  c.bounded c.spans (missing_iff.mpr ⟨t,miss⟩)

end Greedy.Saturation

module

public import FollowUp.AscentClass

/-!
# The complete one-term classification and its two sharp bounds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h : ℕ} {a b : ℕ → ℕ}

theorem start_classification (sh : Shape s d b) (pos : 0 < h) :
    let a := fromStart s b h
    (Bounded a ↔ GoodStart s b h) ∧
    ((∃ q, Automatic q (Hit a)) ↔ GoodStart s b h) ∧
    (Automatic 2 (Hit a) ↔ GoodStart s b h) ∧
    (¬GoodStart s b h → RootPeaks a ∧ ∀ q, ¬Automatic q (Hit a)) := by
  have p := fromStart_run sh pos
  have e := p.start_iff rfl pos
  refine ⟨e,?_,?_,fun f => ⟨p.peak_order (mt e.mp f),p.no_base (mt e.mp f)⟩⟩
  · exact (p.some_base.trans p.finite_test.symm).trans e
  refine ⟨fun t => e.mp (p.quadratic.automatic_bounded p.inc t),fun g => ?_⟩
  have y := p.automatic (e.mpr g)
  have eq := g.1
  subst s
  exact y

theorem reverse_uniform (ph : 0 < d) :
    IsLeast {B : ℕ | ∀ h, 0 < h → Bounded (fromStart 2 (reversePair d) h) →
      ∀ i, gap (fromStart 2 (reversePair d) h) i ≤ B} (2*d+2) := by
  constructor
  · intro h p bd i
    have t := fromStart_run (reverse_shape d) p
    exact t.reverse_upper rfl p ((t.reverse_iff rfl p).mp bd) i
  intro B e
  obtain ⟨i,g⟩ := (reverse_sharp_start ph).1
  have b := ((reverse_classification d d ph).1).mpr le_rfl
  exact g ▸ e d ph b i

end Greedy.Stair

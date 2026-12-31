module

public import FollowUp.AscentIsolated

/-!
# All shapes with at least three summands have square-root peaks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h : ℕ} {a b : ℕ → ℕ}

/-- The auxiliary bound on the offsets need not be sharp. -/
theorem Run.tighten (p : Run s d h b a) :
    ∃ r < s, Run s (b r) h b a := by
  obtain ⟨r,hr,e⟩ := exists_max_image (range s) b
    ⟨0,mem_range.mpr p.toShape.pos⟩
  exact ⟨r,mem_range.mp hr,⟨p.size,fun _ l => e _ (mem_range.mpr l),p.zero⟩,p.inc,p.full⟩

theorem Run.many_unbounded (p : Run s d h b a) (sz : 3 ≤ s)
    (o : a 0 = h) (pos : 0 < h) : ¬Bounded a := by
  obtain ⟨r,top,u⟩ := p.tighten
  rcases eq_or_lt_of_le sz with e|e
  · subst s
    exact u.three o pos top rfl
  exact u.four o pos e top rfl

theorem single_many (sh : Shape s d b) (sz : 3 ≤ s) (pos : 0 < h) :
    let a := fromStart s b h
    ¬Bounded a ∧ RootPeaks a ∧ ∀ q, ¬Automatic q (Hit a) := by
  have p := fromStart_run sh pos
  have v := p.many_unbounded sz rfl pos
  exact ⟨v,p.peak_order v,p.no_base v⟩

theorem single_many_witness (sh : Shape s d b) (sz : 3 ≤ s) (pos : 0 < h) :
    ∃ i, 0 < i ∧ critical s d < gap (fromStart s b h) i := by
  have p := fromStart_run sh pos
  obtain ⟨i,l,w⟩ := p.unbounded_iff.mp (single_many sh sz pos).1
  exact ⟨i,p.inc.lt_iff_lt.mp l,(surplus_iff sh.size).mp w⟩

end Greedy.Stair

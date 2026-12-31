module

public import FollowUp.WeightedComparison

/-!
# Equality propagates to the first term

The spacing contradiction uses the shared smaller stream at the two
larger outputs. There is no restriction on the duration of the tail.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Successive

variable {F G : Form} {a : ℕ → ℤ} {b : ℤ → ℤ} {u : ℕ} {k : ℤ}

namespace Comparison
variable (p : Comparison F G a b u k)
include p

theorem source_nat (ne : a u ≠ b k) : Output F a (At G b k) := by
  have gt := p.later.1
  have no : ¬ Occurs a (At G b k) := by
    rintro ⟨i,eq⟩
    have hi := p.run.inc.lt_iff_lt.mp (gt.trans_eq eq.symm)
    obtain ⟨t,v⟩ := p.common.occurs (show u+1 ≤ i by omega)
    exact p.line.avoid' k t (eq.symm.trans v.symm)
  rcases p.run.cover p.test.f p.test.g ((p.run.pos _).trans gt) no with h|h
  · exact h
  exact (p.different ne (Weighted.close_nat p.test.g p.run.inc ⟨u,rfl⟩ h
    p.band.2.2.1 p.band.2.2.2)).elim

theorem source_int (ne : a u ≠ b k) : Produces F b (G.value a u) := by
  have gt := p.later.2.1
  have no : ¬ Selected b (G.value a u) := by
    rintro ⟨i,eq⟩
    have hi := p.line.inc.lt_iff_lt.mp (gt.trans_eq eq.symm)
    obtain ⟨t,v⟩ := p.common.selected (show k+1 ≤ i by omega)
    exact p.run.swap.avoids p.test.g.wide u t (eq.symm.trans v.symm)
  rcases p.line.cover _ no with h|h
  · exact h
  exact (p.different ne (close_int p.test.g p.line.inc h ⟨k,rfl⟩
    p.band.2.2.1 p.band.2.2.2)).elim

theorem previous : a u=b k := by
  by_contra ne
  obtain ⟨i,v⟩ := p.source_int ne
  have hi := (increasing p.test.f p.line.inc).lt_iff_lt.mp
    (p.later.2.2.2.trans_eq v.symm)
  have h : Output F a (G.value a u) :=
    ⟨_,(into_nat p.common F (show k+1 ≤ i by omega)).trans v⟩
  exact p.different ne (Weighted.close_nat p.test.f p.run.inc h (p.source_nat ne)
    p.band.1 p.band.2.1)

end Comparison

theorem restore (p : Test F G) (h : Run F G a) (q : Line F G b) (v : Aligned a b u k) :
    ∃ i, Aligned a b 0 i := by
  induction u generalizing k with
  | zero => exact ⟨k,v⟩
  | succ u ih =>
    have eq : k=k-1+1 := by omega
    have c : Comparison F G a b u (k-1) :=
      ⟨p,h,q,by rwa [sub_add_cancel]⟩
    exact ih (v.back _ _ rfl eq c.previous)

end Greedy.Weighted

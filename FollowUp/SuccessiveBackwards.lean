module

public import FollowUp.SuccessiveAlignment

/-!
# Backwards uniqueness when both streams are at least three apart

If the next selected terms agree, the two predecessors differ by at
most two. The two long-window outputs through the predecessors have
that same difference. If distinct, each needs a short-window source
in the other sequence. Both sources would belong to the shared tail.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r u : ℕ} {k : ℤ}

namespace Junction
variable (p : Junction r a b u k)
include p

theorem steps :
    a u < win (r+1) b k ∧ b k < (consecutive (r+1)).value a u ∧
    (consecutive r).value a u < win (r+1) b k ∧
    win r b k < (consecutive (r+1)).value a u := by
  have hr := p.big
  have h := (is_rule (show 2 ≤ r by omega)).forward
  have v : a (u+(consecutive r).d) < (consecutive r).value a u :=
    h.above a p.run.pos u _ (p.run.pos _)
  have j := p.run.inc.monotone (show u ≤ u+(consecutive r).d by omega)
  have := p.near
  have := p.last
  have := p.compare_long
  have := tail (show 2 ≤ r by omega) a u
  have := win_last r b k
  omega

theorem from_nat (ne : a u ≠ b k) :
    Output (consecutive r) a (win (r+1) b k) := by
  have hr := p.big
  have gt := p.steps.1
  have no : ¬ Occurs a (win (r+1) b k) := by
    rintro ⟨i,eq⟩
    have hi := p.run.inc.lt_iff_lt.mp (gt.trans_eq eq.symm)
    obtain ⟨t,v⟩ := p.common.occurs (show u+1 ≤ i by omega)
    exact p.system.avoid' k t (eq.symm.trans v.symm)
  have f := is_rule (show 2 ≤ r by omega)
  have g := is_rule (show 2 ≤ r+1 by omega)
  rcases p.run.cover f g ((p.run.pos _).trans gt) no with h|h
  · exact h
  have := p.near
  have := p.compare_long
  have v := close_nat p.run.inc (show 3 ≤ r+1 by omega)
    (show Output (consecutive (r+1)) a ((consecutive (r+1)).value a u) from ⟨u,rfl⟩)
    h (by omega) (by omega)
  omega

theorem from_int (ne : a u ≠ b k) :
    Generated r b ((consecutive (r+1)).value a u) := by
  have hr := p.big
  have gt := p.steps.2.1
  have no : ¬ Selected b ((consecutive (r+1)).value a u) := by
    rintro ⟨i,eq⟩
    have hi := p.system.inc.lt_iff_lt.mp (gt.trans_eq eq.symm)
    obtain ⟨t,v⟩ := p.common.selected (show k+1 ≤ i by omega)
    exact p.run.swap.avoids (is_rule (show 2 ≤ r+1 by omega)).wide u t (eq.symm.trans v.symm)
  rcases p.system.cover _ no with h|h
  · exact h
  have := p.near
  have := p.compare_long
  have v := no_close p.system.inc (show 3 ≤ r+1 by omega)
    (show Generated (r+1) b (win (r+1) b k) from ⟨k,rfl⟩) h (by omega) (by omega)
  omega

theorem previous : a u=b k := by
  by_contra ne
  have hr := p.big
  obtain ⟨t,v⟩ := p.from_int ne
  have hi := (ordered p.system.inc (show 0 < r by omega)).lt_iff_lt.mp
    (p.steps.2.2.2.trans_eq v.symm)
  have u' := p.common.move_int (show 0 < r by omega) (show k+1 ≤ t by omega)
  have h : Output (consecutive r) a ((consecutive (r+1)).value a u) :=
    ⟨_,u'.trans v⟩
  have := p.near
  have := p.compare_long
  have := close_nat p.run.inc hr h (p.from_nat ne) (by omega) (by omega)
  omega

end Junction

theorem restore (hr : 3 ≤ r) (h : Run (consecutive r) (consecutive (r+1)) a)
    (p : System r b) (v : Aligned a b u k) : ∃ i, Aligned a b 0 i := by
  induction u generalizing k with
  | zero => exact ⟨k,v⟩
  | succ u ih =>
    have eq : k=k-1+1 := by omega
    have q : Junction r a b u (k-1) :=
      ⟨hr,h,p,by rwa [sub_add_cancel]⟩
    exact ih (v.back _ _ rfl eq q.previous)

end Greedy.Successive

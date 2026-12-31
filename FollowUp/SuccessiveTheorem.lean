module

public import FollowUp.SuccessiveBackwards

/-!
# No eventual period for any two successive forbidden lengths

The greedy indicator cannot be the positive half of a two-sided
solution. Such a solution contains zero, forcing the sum of the first
r-1 terms to be absent before the first possible positive output.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several Finset

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r : ℕ} {k : ℤ}

theorem before_one (p : System r b) (first : b k=1) : b (k-1)=0 := by
  obtain ⟨i,eq⟩ := p.zero
  have t := p.inc (show k-1 < k by omega)
  have u := p.inc.lt_iff_lt.mp (show b i < b k by omega)
  have v := p.inc.monotone (show i ≤ k-1 by omega)
  omega

theorem early_hole (p : System r b) (first : b k=1) :
    0 < win r b (k-1) ∧ win r b (k-1) < win r b k := by
  have hr := p.size
  refine ⟨?_,ordered p.inc (by omega) (show k-1<k by omega)⟩
  have eq := win_first (r-1) b (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),before_one p first,sub_add_cancel,zero_add] at eq
  rw [eq,win]
  apply sum_pos _ (nonempty_range_iff.mpr (by omega))
  intro j _
  have := p.inc.monotone (show k ≤ k+j by omega)
  omega

theorem no_alignment (h : Run (consecutive r) (consecutive (r+1)) a)
    (p : System r b) (v : Aligned a b 0 k) : False := by
  have hr := p.size
  have f := is_rule hr
  have g := is_rule (show 2 ≤ r+1 by omega)
  obtain ⟨pos,lo⟩ := early_hole p (v.here.symm.trans h.first)
  have eq := v.window (show 0 < r by omega) 0
  rw [Nat.add_zero,Nat.cast_zero,add_zero] at eq
  rw [← eq] at lo
  have hi : win r b (k-1) < (consecutive (r+1)).value a 0 := by
    rw [tail hr]
    have := h.pos (0+r)
    omega
  have no : ¬ Occurs a (win r b (k-1)) := by
    rintro ⟨i,out⟩
    obtain ⟨t,ht⟩ := v.occurs (Nat.zero_le i)
    exact p.avoid _ t (out.symm.trans ht.symm)
  rcases h.cover f g pos no with ⟨i,out⟩|⟨i,out⟩
  · exact (lo.trans_le ((f.ordered h.inc).monotone (Nat.zero_le i))).ne out.symm
  exact (hi.trans_le ((g.ordered h.inc).monotone (Nat.zero_le i))).ne out.symm

theorem large_nonperiodic (hr : 3 ≤ r)
    (h : Run (consecutive r) (consecutive (r+1)) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  intro ev
  obtain ⟨b,⟨p⟩⟩ := lift_tail h ev
  have q := p.system (by omega) h
  have aligned : Aligned a b p.u 0 := by
    intro n
    rw [zero_add,p.same]
  obtain ⟨k,v⟩ := restore hr h q aligned
  exact no_alignment h q v

theorem nonperiodic (hr : 2 ≤ r)
    (h : Run (consecutive r) (consecutive (r+1)) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  rcases hr.eq_or_lt with u|u
  · subst r
    exact four_classes (by decide) h (by decide) (by decide)
  exact large_nonperiodic u h

theorem all_lengths (hr : 2 ≤ r) :
    ∃! a, Run (consecutive r) (consecutive (r+1)) a ∧
      ¬ Trap.Eventual (fun n => Occurs a n) := by
  have h := exists_run (is_rule hr).forward (is_rule (show 2 ≤ r+1 by omega)).forward
  exact ⟨_,⟨h,nonperiodic hr h⟩,fun _ q => q.1.unique h⟩

end Greedy.Successive

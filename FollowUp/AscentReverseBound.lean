module

public import FollowUp.AscentReverse

/-!
# An upper bound after deleting the first mark
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a : ℕ → ℕ} {d h i : ℕ}

theorem Run.reverse_descent (p : Run 2 (d+1) h (reversePair d) a) (o : a 0=h)
    (ph : 0 < h) (small : h ≤ d) (big : 2*d+2 < gap a i) :
    ∃ j < i, 2*d+2 < gap a j := by
  have m := p.inc.monotone (Nat.zero_le i)
  obtain ⟨l,e,v⟩ := p.partition.between (show h ≤ a i by omega) (by omega)
  have w := reverse_block p o ph v (by omega)
  have first := (p.reverse_first o ph).1
  have before := p.inc.monotone (Nat.zero_le ((l+1)/2))
  have late : holes 2 (reversePair d) a 0 < a ((l+1)/2) := by
    by_contra! bad
    let z := holes 2 (reversePair d) a 0
    have le : z-a ((l+1)/2) ≤ 2*d+1 := by unfold z; omega
    have f := w _ le
    have nz := p.partition.exclusive (x := z) ⟨_,f.trans (by unfold z; omega)⟩ ⟨0,rfl⟩
    unfold z at nz
    omega
  obtain ⟨k,g,_,len⟩ := p.partition.around w late (by omega)
  rw [p.back] at len
  have base := p.source_below (by omega) k
  have jump := (p.reverse_run o ph).source_below (by omega) (l+1)
  rw [← reverse_shift] at jump
  have lower := p.inc.monotone (show (l+1)/2 ≤ (l+1)/2+pair d ((l+1)%2) by omega)
  exact ⟨k/2+reversePair d (k%2),p.inc.lt_iff_lt.mp (by omega),by omega⟩

theorem Run.reverse_upper (p : Run 2 (d+1) h (reversePair d) a) (o : a 0=h)
    (ph : 0 < h) (small : h ≤ d) (i : ℕ) : gap a i ≤ 2*d+2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra! bad
    obtain ⟨j,l,g⟩ := p.reverse_descent o ph small bad
    exact g.not_ge (ih j l)

end Greedy.Stair

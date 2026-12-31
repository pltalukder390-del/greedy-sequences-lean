module

public import FollowUp.ColumnOffsets

/-!
# A cleared table certifies failure of eventual periodicity

All three parts of the test are necessary. A bit corresponding to a
genuine centred configuration must survive every intersection.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Columns
open Centers Several Thirds

variable {m d e j i k r : ℕ} {w a : ℕ → ℤ}

namespace Encoding

variable (p : Encoding m d e j w r)
include p

theorem straddle :
    (bigger m (input m (m-1)) (input m (2*m-1))).testBit r = true := by
  have := p.pos
  have z := p.gaps (m-1) (by omega)
  have u := p.possible.gap (m-1)
  rw [Nat.sub_add_cancel p.pos] at z u
  have := p.possible.low
  have := p.possible.high
  exact z.greater p.centerGap p.range (by omega) (by omega) (by omega)

theorem clear (hj : j ≤ e) (hi : i < 2*m) : (clearAt m d e j i).testBit r = true := by
  rw [clearAt,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · apply every_bit p.range
    intro k hk
    exact (p.read_F (show k+d < 2*m by omega)).apart (p.read_row hi)
      (by have := p.possible.avoidF i k; omega)
  apply every_bit p.range
  intro k hk
  exact (p.read_G hj (show k+e < 2*m by omega)).apart (p.read_row hi)
    (by have := p.possible.avoidG i k; omega)

theorem covered (hj : j ≤ e) (hi : i+1 < 2*m) {x : ℤ} {s : Bits}
    (lo : w i < x) (lt : x < w (i+1)) (v : Models r s (x-3*w 0)) :
    (hit m d e j s).testBit r = true := by
  rw [hit,Nat.testBit_or,Bool.or_eq_true]
  rcases p.possible.cover i hi x lo lt with ⟨k,hk,eq⟩|⟨k,hk,eq⟩
  · exact Or.inl (some_bit _ (show k < 2*m-d by omega)
      ((p.read_F hk).same v p.range (by omega)))
  exact Or.inr (some_bit _ (show k < 2*m-e by omega)
    ((p.read_G hj hk).same v p.range (by omega)))

theorem filled (hj : j ≤ e) (hi : i+1 < 2*m) (n : ℕ) (x : ℤ) (s : Bits)
    (lo : w i < x) (up : x ≤ w (i+1)) (bound : w (i+1) ≤ x+n)
    (v : Models r s (x-3*w 0)) :
    (fill m d e j (row m (i+1)) n s).testBit r = true := by
  induction n generalizing x s with
  | zero => exact v.same (p.read_row hi) p.range (by omega)
  | succ n ih =>
    rw [fill,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    rcases up.eq_or_lt with eq|lt
    · exact Or.inl (v.same (p.read_row hi) p.range (by omega))
    refine Or.inr ⟨p.covered hj hi lo lt v,ih (x+1) (next m s) (by omega) (by omega) (by omega) ?_⟩
    have := p.base
    have := p.limits hi
    rw [show x+1-3*w 0=x-3*w 0+1 by omega]
    exact v.step p.range (by omega)

theorem survives (hj : j ≤ e) : (allowed m d e j).testBit r = true := by
  simp only [allowed,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨⟨p.straddle,every_bit p.range _ (fun i hi => p.clear hj hi)⟩,?_⟩
  apply every_bit p.range
  intro i hi
  have u := p.possible.up (show i < i+1 by omega)
  have v := p.possible.gap i
  have l : i < 2*m := by omega
  refine p.filled hj (by omega : i+1 < 2*m) 3 (w i+1) _ (by omega) (by omega)
    (by omega) ?_
  rw [show w i+1-3*w 0=w i-3*w 0+1 by omega]
  exact (p.read_row l).step p.range (by have := p.base; have := p.limits l; omega)

end Encoding

theorem impossible (hm : 0 < m) (cap : m ≤ 4) (hj : j ≤ e)
    (none : allowed m d e j = 0) : ¬ Possible m d e j w := by
  intro p
  obtain ⟨r,u⟩ := encode p hm cap
  have v := u.survives hj
  simp [none] at v

theorem exclude (hd : 0 < d) (he : 0 < e) (hj : j ≤ e)
    (h : Run (marks d []) (marks e [j]) a) (fd : d ≤ m) (ge : e ≤ m)
    (cap : m ≤ 4) (none : allowed m d e j=0) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  intro ev
  obtain ⟨_,p⟩ := grid_test hd he hj h fd ge ev
  exact impossible (hd.trans_le fd) cap hj none p

end Greedy.Columns

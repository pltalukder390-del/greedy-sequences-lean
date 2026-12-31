module

public import FollowUp.ColumnValues

/-!
# Encoding every local configuration in the test

There are 2m-1 gaps and one distance from the last negative term to
zero. These 2m quantities all lie in {1,2,3,4}. Each needs two bits.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Columns
open Centers

structure Encoding (m d e j : ℕ) (w : ℕ → ℤ) (r : ℕ) : Prop where
  pos : 0 < m
  small : m ≤ 4
  possible : Possible m d e j w
  range : r < 2^(4*m)
  gaps : ∀ i, i+1 < 2*m → Models r (input m i) (w (i+1)-w i)
  centerGap : Models r (input m (2*m-1)) (-w (m-1))

variable {m d e j i k r : ℕ} {w : ℕ → ℤ}

theorem encode (p : Possible m d e j w) (hm : 0 < m) (cap : m ≤ 4) :
    ∃ r, Encoding m d e j w r := by
  let v (i : ℕ) := if i+1 < 2*m then w (i+1)-w i else -w (m-1)
  have valid (i : ℕ) (_ : i < 2*m) : 1 ≤ v i ∧ v i ≤ 4 := by
    unfold v
    split
    · have := p.gap i
      have := p.up (show i < i+1 by omega)
      omega
    have h := p.gap (m-1)
    rw [Nat.sub_add_cancel hm] at h
    have := p.low
    have := p.high
    omega
  obtain ⟨r,hi,ok⟩ := inputs m v valid
  refine ⟨r,hm,cap,p,hi,?_,?_⟩
  · intro i h
    simpa only [v,ite_eq_left h] using ok i (by omega)
  simpa [v,show ¬ (2*m-1+1 < 2*m) by omega] using ok (2*m-1) (by omega)

namespace Encoding

variable (p : Encoding m d e j w r)
include p

theorem distance (k : ℕ) : w k ≤ w 0+4*k := by
  induction k with
  | zero => simp
  | succ k ih => have := p.possible.gap k; omega

theorem base : -15 ≤ w 0 ∧ w 0 < 0 := by
  have := p.small
  have := p.distance m
  have := p.possible.high
  have := p.possible.low
  have := p.possible.up.monotone (Nat.zero_le (m-1))
  omega

theorem limits (hk : k < 2*m) : 0 ≤ w k-w 0 ∧ w k-w 0 ≤ 28 := by
  have := p.small
  have := p.distance k
  have := p.possible.up.monotone (Nat.zero_le k)
  omega

theorem read_offset (hk : k < 2*m) : Models r (offset m k) (w k-w 0) := by
  induction k with
  | zero => rw [sub_self]; exact read_zero _
  | succ k ih =>
    have e := (ih (by omega)).add (p.gaps _ hk) (by have := p.limits hk; omega)
    rw [show w k-w 0+(w (k+1)-w k)=w (k+1)-w 0 by omega] at e
    exact e

theorem read_center : Models r (center m) (-w 0) := by
  have := p.pos
  have q := (p.read_offset (show m-1 < 2*m by omega)).add p.centerGap (by have := p.base; omega)
  rwa [show w (m-1)-w 0+-w (m-1) = -w 0 by omega] at q

theorem read_row (hk : k < 2*m) : Models r (row m k) (w k-3*w 0) := by
  have := p.base
  have := p.limits hk
  have t := p.read_center.add p.read_center (by omega)
  have q := (p.read_offset hk).add t (by omega)
  rwa [show w k-w 0+(-w 0+-w 0)=w k-3*w 0 by omega] at q

theorem read_F (hk : k+d < 2*m) :
    Models r (outF m d k) (first d w k-3*w 0) := by
  have l : k < 2*m := by omega
  have := p.base
  have := p.limits l
  have := p.limits hk
  have t := (p.read_offset l).add (p.read_offset hk) (by omega)
  have q := t.add p.read_center (by omega)
  rwa [show w k-w 0+(w (k+d)-w 0)+-w 0=first d w k-3*w 0 by unfold first; omega] at q

theorem read_G (lt : j ≤ e) (hk : k+e < 2*m) :
    Models r (outG m e j k) (second e j w k-3*w 0) := by
  have l : k < 2*m := by omega
  have u : k+j < 2*m := by omega
  have := p.limits l
  have := p.limits u
  have := p.limits hk
  have t := (p.read_offset l).add (p.read_offset u) (by omega)
  have q := t.add (p.read_offset hk) (by omega)
  rwa [show w k-w 0+(w (k+j)-w 0)+(w (k+e)-w 0)=second e j w k-3*w 0 by
    unfold second; omega] at q

end Encoding
end Greedy.Columns

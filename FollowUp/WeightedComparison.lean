module

public import FollowUp.WeightedExtension

/-!
# A comparison at the last possible difference

Only the coefficients at position zero act on the two predecessors.
All the other inputs agree. The larger output in each sequence
is beyond both smaller outputs.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Successive

variable {F G : Form} {a : ℕ → ℤ} {b : ℤ → ℤ} {u : ℕ} {k i : ℤ}

theorem shared (h : Aligned a b u k) (T : Form) (n : ℕ) :
    T.value a (u+n)=At T b (k+n) := by
  rw [natural,At]
  apply score_same
  intro j _
  rw [Nat.add_assoc,h,Nat.cast_add,add_assoc]

theorem into_nat (h : Aligned a b u k) (T : Form) (hi : k ≤ i) :
    T.value a (u+(i-k).toNat)=At T b i := by
  have q := shared h T (i-k).toNat
  rwa [Int.toNat_of_nonneg (by omega),add_sub_cancel] at q

theorem first_change (h : Aligned a b (u+1) (k+1)) (f : Rule F) :
    F.value a u - At F b k = F.c 0*(a u-b k) := by
  have later (j : ℕ) (t : 0 < j) : a (u+j)=b (k+j) := by
    have w := h (j-1)
    rwa [show u+1+(j-1)=u+j by omega,show k+1+↑(j-1:ℕ)=k+j by omega] at w
  have z := change_first (v := fun j => a (u+j)) (w := fun j : ℕ => b (k+j)) f.wide later
  rw [natural,At]
  simpa only [Nat.add_zero,Nat.cast_zero,add_zero] using z

structure Comparison (F G : Form) (a : ℕ → ℤ) (b : ℤ → ℤ) (u : ℕ) (k : ℤ) : Prop where
  test : Test F G
  run : Run F G a
  line : Line F G b
  common : Aligned a b (u+1) (k+1)

namespace Comparison
variable (p : Comparison F G a b u k)
include p

theorem near : -2 ≤ a u-b k ∧ a u-b k ≤ 2 := by
  have s := p.test.slopes
  have := p.run.gap_three p.test.f p.test.g s.1 (by omega) u
  have := p.line.gap p.test k
  have := p.run.inc (show u < u+1 by omega)
  have := p.line.inc (show k < k+1 by omega)
  have := p.common.here
  omega

theorem diff (T : Form) (f : Rule T) :
    -(2*T.c 0) ≤ T.value a u-At T b k ∧ T.value a u-At T b k ≤ 2*T.c 0 := by
  rw [first_change p.common f]
  have t := f.nonnegative 0 f.wide
  have l := mul_le_mul_of_nonneg_left p.near.1 t
  have r := mul_le_mul_of_nonneg_left p.near.2 t
  constructor <;> linarith only [l,r]

theorem later :
    a u < At G b k ∧ b k < G.value a u ∧
    F.value a u < At G b k ∧ At F b k < G.value a u := by
  have := p.diff F p.test.f
  have := p.diff G p.test.g
  have := start_lt p.test.f p.run.inc p.run.pos u
  have := p.test.ahead p.run.inc (p.run.pos _) u
  have := p.test.active
  have := p.near
  omega

theorem band :
    -F.slope < G.value a u-At G b k ∧ G.value a u-At G b k < F.slope ∧
    -G.slope < G.value a u-At G b k ∧ G.value a u-At G b k < G.slope := by
  have := p.test.spacing
  have := p.test.slopes
  have := p.diff G p.test.g
  omega

theorem different (ne : a u ≠ b k) : G.value a u ≠ At G b k := by
  apply sub_ne_zero.mp
  rw [first_change p.common p.test.g]
  exact mul_ne_zero p.test.active.ne' (sub_ne_zero.mpr ne)

end Comparison
end Greedy.Weighted

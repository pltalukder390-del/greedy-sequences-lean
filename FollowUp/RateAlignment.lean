module

public import FollowUp.RateInterior

/-!
# Two grids with a common integer parameter

The common parameter r indexes both partitions. Its quotient by WM
selects a source block and its quotient by WN a target block. Whenever
the points have these indices, cross multiplication controls their
separation in normalized coordinates.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

theorem grid_compare {W g m r i : ℕ} (pw : 0 < W) (pg : 0 < g) (pm : 0 < m)
    (e : index W i g = r/(W*m)) :
    m*i ≤ g*r + m*(g*W) ∧ g*r ≤ m*i + m*(g*W) := by
  have up := index_upper pw pg i
  have lo := index_lower W i g
  rw [e] at up lo
  have a : r < W*m*(r/(W*m)+1) := by
    rw [Nat.mul_comm (W*m),← Nat.div_lt_iff_lt_mul (Nat.mul_pos pw pm)]
    omega
  have d := Nat.mul_div_le r (W*m)
  constructor
  · calc
      _ ≤ m*(g*W*(r/(W*m)+1)) := Nat.mul_le_mul_left _ up.le
      _ = g*(W*m*(r/(W*m))) + m*(g*W) := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ d) _
  calc
    _ ≤ g*(W*m*(r/(W*m)+1)) := Nat.mul_le_mul_left _ a.le
    _ = m*(g*W*(r/(W*m))) + m*(g*W) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ lo) _

theorem in_arena {N M g W K r i x : ℕ} (pw : 0 < W) (pg : 0 < g)
    (pk : 0 < K) (pn : 0 < N) (pm : 0 < M)
    (bn : 4*K*(g*W) ≤ N) (bm : 4*K*(g*W) ≤ M)
    (left : 2*N ≤ K*i) (right : K*i+N ≤ K*N)
    (src : index W i g = r/(W*M)) (dst : index W x g = r/(W*N)) :
    x ∈ arena K M := by
  obtain ⟨si,sr⟩ := grid_compare pw pg pm src
  obtain ⟨tx,tr⟩ := grid_compare pw pg pn dst
  have lim₁ : 4*(K*(M*(g*W))) ≤ N*M := by
    rw [show 4*(K*(M*(g*W))) = 4*K*(g*W)*M by ring]
    exact Nat.mul_le_mul_right _ bn
  have lim₂ : 4*(K*(N*(g*W))) ≤ N*M := by
    rw [show 4*(K*(N*(g*W))) = N*(4*K*(g*W)) by ring]
    exact Nat.mul_le_mul_left _ bm
  have l : 2*(N*M) ≤ K*(M*i) := by
    rw [show 2*(N*M) = M*(2*N) by ring,show K*(M*i) = M*(K*i) by ring]
    exact Nat.mul_le_mul_left _ left
  have u : K*(M*i)+N*M ≤ K*(N*M) := by
    rw [show K*(M*i)+N*M = M*(K*i+N) by ring,show K*(N*M)=M*(K*N) by ring]
    exact Nat.mul_le_mul_left _ right
  have a := Nat.mul_le_mul_left K si
  have b := Nat.mul_le_mul_left K sr
  have c := Nat.mul_le_mul_left K tx
  have d := Nat.mul_le_mul_left K tr
  rw [Nat.mul_add] at a b c d
  have pos := Nat.mul_pos pn pm
  have l' : M < K*x := by
    apply (Nat.mul_lt_mul_left pn).mp
    rw [show N*(K*x) = K*(N*x) by ring]
    omega
  have u' : x ≤ M := by
    apply (Nat.mul_le_mul_left_iff pn).mp
    apply (Nat.mul_le_mul_left_iff pk).mp
    omega
  have xp : 0 < x := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at l'
    omega
  exact mem_arena.mpr ⟨⟨xp,u'⟩,l'⟩

end Greedy.Rates

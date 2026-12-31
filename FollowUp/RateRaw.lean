module

public import FollowUp.RateShift

/-!
# Transplanting most sites to another scale

The source set need only be contained in its interval. Its admissibility
is used later to exclude sums that remain inside one grid cell.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def transplant (b : Box) (A : Finset ℕ) (K L W N M u : ℕ) (win : ℕ → Label) : Finset ℕ :=
  kept b W K M L (feasible b A W N M u) win

theorem Smooth.copy_size {b : Box} {A : Finset ℕ} {n K W N M : ℕ}
    (s : Smooth b K (n*K)) (hn : 1 ≤ n) (hk : K = 2^n)
    (pw : 0 < W) (bn : large K b.G W N) (bm : large K b.G W M) (sub : A ⊆ Icc 1 N) :
    ∃ u win, Coherent (arena K M) (options b W M) win ∧
      K*M*A.card ≤ K*N*(transplant b A K (n*K) W N M u win).card + 14*N*M := by
  have pk : 0 < K := by rw [hk]; exact Nat.pow_pos (by decide)
  obtain ⟨u,_,hu⟩ := s.shift A pw pk bn bm
  obtain ⟨win,co,hx⟩ := s.winners hn hk pw bm.grid (feasible b A W N M u)
  refine ⟨u,win,co,?_⟩
  have hi := inner_loss sub pk (bn.le s.top pw)
  let C := transplant b A K (n*K) W N M u win
  let F := ∑ x ∈ arena K M, b.raw (feasible b A W N M u x)
  apply (Nat.mul_le_mul_left_iff s.pos).mp
  calc
    _ = M*b.mass*(K*A.card) := by ring
    _ ≤ M*b.mass*(K*(Rates.inner A K N).card+4*N) := Nat.mul_le_mul_left _ hi
    _ = K*(M*b.mass*(Rates.inner A K N).card)+4*N*M*b.mass := by ring
    _ ≤ K*(N*F)+4*N*M*b.mass := Nat.add_le_add_right (Nat.mul_le_mul_left K hu) _
    _ = N*(K*F)+4*N*M*b.mass := by ring
    _ ≤ N*(K*b.mass*C.card+10*M*b.mass)+4*N*M*b.mass :=
      Nat.add_le_add_right (Nat.mul_le_mul_left N hx) _
    _ = b.mass*(K*N*C.card+14*N*M) := by ring

end Greedy.Rates

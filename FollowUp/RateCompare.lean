module

public import FollowUp.RatePatch

/-!
# Finite comparison from a smooth multiplier box

The bound is integral and uniform in the two endpoints. The cost is
four units for the source margins, ten for the shared choice, and one
for repair, measured in units of 1/K of the target interval.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def thresholdSize (G K : ℕ) : ℕ := 4*K*(G*G*width G K)

theorem Smooth.compare {b : Box} {n K N M : ℕ} {A : Finset ℕ}
    (s : Smooth b K (n*K)) (hn : 1 ≤ n) (hk : K = 2^n)
    (bn : thresholdSize b.G K ≤ N) (bm : thresholdSize b.G K ≤ M)
    (sub : A ⊆ Icc 1 N) (free : ConsecutiveSumFree A) :
    ∃ D ⊆ Icc 1 M, ConsecutiveSumFree D ∧
      K*M*A.card ≤ K*N*D.card + 15*N*M := by
  have pk : 0 < K := by rw [hk];exact Nat.pow_pos (by decide)
  let W := width b.G K
  have pw : 0 < W := Nat.mul_pos (Nat.mul_pos s.top (Nat.pow_pos pk)) (Nat.pow_pos (by omega))
  obtain ⟨u,win,co,raw⟩ := s.copy_size hn hk pw bn bm sub
  let C := transplant b A K (n*K) W N M u win
  have alloc : Allocation b K (n*K) W M win := ⟨s,Nat.mul_pos hn pk,pw,bm,co⟩
  have guard : Guarded C (cuts b W M K) := alloc.guarded free N u
  have rangeC : C ⊆ arena K M := transplant_sub
  obtain ⟨D,r⟩ := repair_exists C (fun _ h => (mem_arena.mp (rangeC h)).1.1)
  have repaired := Nat.mul_le_mul_left K (guard.bound rangeC r)
  rw [Nat.mul_add] at repaired
  have rep : K*C.card ≤ K*D.card + M :=
    repaired.trans (Nat.add_le_add_left (s.patch_cost pk M) _)
  refine ⟨D,fun _ h => (mem_filter.mp (rangeC (r.sub h))).1,r.free,?_⟩
  calc
    _ ≤ K*N*C.card+14*N*M := raw
    _ = N*(K*C.card)+14*N*M := by ring
    _ ≤ N*(K*D.card+M)+14*N*M := Nat.add_le_add_right (Nat.mul_le_mul_left _ rep) _
    _ = _ := by ring

end Greedy.Rates

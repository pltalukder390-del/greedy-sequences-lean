module

public import FollowUp.PairPeak

/-!
# The middle pair and the first smaller problem
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

variable {k s : ℕ} {S : Finset ℤ} {z : ℤ}

theorem peak_pos (i : ℕ) : 0 < seq i := standard.pos i

theorem edge_bound (k : ℕ) : seq (k+1) ≤ stop k := by
  unfold seq stop
  omega

namespace Good
variable (h : Good k S)
include h

theorem filled (lo : (lastInput (stop k):ℤ) < z) (hi : z ≤ stop k) :
    z ∈ S ↔ z ∉ sums S := by
  refine ⟨free_iff.mp h.valid z,fun no => ?_⟩
  by_contra miss
  have e := pair_tail h.within h.valid (by rw [h.size]; unfold stop; omega)
  have hit : z ∈ exceptions pairWindow (enum S (stop k)) (stop k) := by
    unfold exceptions free
    rw [enum_terms h.within,← limited_sums h.within]
    simp only [mem_sdiff,mem_Ioc,mem_union,mem_cut]
    exact ⟨⟨by omega,hi⟩,by tauto⟩
  rw [← e] at hit
  exact lo.not_ge ((exception_mem h.run.toOrdered).mp hit).2.1

theorem right_end : ((stop k:ℤ)-1) ∈ S ∧ (stop k:ℤ) ∈ S := by
  constructor
  · apply (h.filled (by unfold lastInput stop;split <;> omega) (by omega)).mpr
    intro hit
    have := h.last_bound hit (by omega)
    unfold stop at *
    omega
  apply (h.filled (by unfold lastInput stop;split <;> omega) le_rfl).mpr
  intro hit
  have := h.last_bound hit le_rfl
  unfold stop at *
  omega

theorem middle_rank :
    rank (pairWindow.out (enum S (stop k))) (seq (k+1)).toNat = half k := by
  have lo := peak_pos (k+1)
  have hi := edge_bound k
  have small : (seq (k+1)).toNat ≤ stop k := by omega
  have v := index_count h.run.toOrdered h.peak.2
  have part := h.run.partition small
  have e := (optimal h.run standard small).2
  have t := index_count standard.toOrdered (show seq (k+1)=seq (k+1) from rfl)
  rw [t,v] at e
  have le := card_le_card (exceptions_mono (w:=pairWindow) h.run.toOrdered small)
  have eq := h.balance
  unfold errors at eq
  have r : (seq (k+1)).toNat = half k+k+2 := by unfold half seq;omega
  omega

theorem early_pos (p : 1 ≤ k) :
    enum S (stop k) (half k-1) = seq (half k-1) ∧
    enum S (stop k) (half k) = seq (half k) := by
  have s : 1 ≤ half k := by unfold half;omega
  have e : half k - 1 + 1 = half k := by omega
  have hi := edge_bound k
  have pos := peak_pos (k+1)
  have l := (pairWindow.ordered h.run.toOrdered).lt_rank.mp
    (show half k-1 < rank (pairWindow.out (enum S (stop k))) (seq (k+1)).toNat by
      rw [h.middle_rank];omega)
  rw [pair_formula,e] at l
  have ps := h.run.pos (half k-1)
  have t := lower_term h.run standard
    (show enum S (stop k) (half k) ≤ stop k by omega)
  have q := lower_term h.run standard
    (show enum S (stop k) (half k-1) ≤ stop k by have := peak_pos (half k);omega)
  have out : enum S (stop k) (half k-1) + enum S (stop k) (half k) ∉ S := by
    have g := enum_adj h.within
      (show half k-1+1 < S.card by rw [h.size];unfold half;omega)
    rw [e] at g
    exact fun mem => free_iff.mp h.valid _ mem (mem_sums.mpr ⟨_,_,g,rfl⟩)
  have st := next_value (half k-1)
  rw [e] at st
  have near : seq (k+1) ≤ 3*(half k:ℤ)+2 ∧
      (seq (k+1)=3*(half k:ℤ)+2 → seq k=3*(half k:ℤ)+1) := by
    unfold seq half
    omega
  have nx := ne_of_mem_of_not_mem h.together.2.1 out
  have ny := ne_of_mem_of_not_mem h.together.1 out
  omega

end Good
end Greedy.Pairs

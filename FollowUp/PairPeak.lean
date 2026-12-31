module

public import FollowUp.PairOrdering

/-!
# Two compulsory terms in every optimizer on [1,3k+2]

At a maximal set the first sum above the endpoint is exactly the
next integer. Both of its summands are then forced separately.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

def stop (k : ℕ) := 3*k+2
def half (k : ℕ) := (k+1)/2
def smaller (k : ℕ) := (k-1)/4
def width (k : ℕ) := k/2-1

structure Good (k : ℕ) (S : Finset ℤ) : Prop where
  within : Below S (stop k)
  valid : PairFree S
  size : S.card=2*k+2

noncomputable def used (k : ℕ) (S : Finset ℤ) := (cut (sums S) (stop k)).card
noncomputable def extra (k : ℕ) (S : Finset ℤ) := k-used k S

variable {k n : ℕ} {S : Finset ℤ} {a : ℕ → ℤ}

theorem next_value (i : ℕ) : seq i + seq (i+1) = 3*((i:ℤ)+1) := LongPair.seq_sum i

theorem term_upper (p : Valid pairWindow a n) {i : ℕ} (le : a i ≤ n) :
    a i ≤ seq (i+errors pairWindow a n) := by
  have sub : exceptions pairWindow a (a i).toNat ⊆ exceptions pairWindow a n :=
    exceptions_mono p.toOrdered (by omega)
  exact (upper_term p standard le).trans
    (standard.inc.monotone (Nat.add_le_add_left (card_le_card sub) i))

namespace Good
variable (h : Good k S)
include h

theorem run : Valid pairWindow (enum S (stop k)) (stop k) := pair_valid h.within h.valid

theorem used_rank : used k S = rank (pairWindow.out (enum S (stop k))) (stop k) :=
  sum_rank h.within

theorem balance : used k S + errors pairWindow (enum S (stop k)) (stop k)=k := by
  have p := h.run.partition le_rfl
  rw [enum_rank h.within,h.size,← h.used_rank] at p
  unfold errors
  unfold stop at *
  omega

theorem used_le : used k S ≤ k := Nat.le.intro h.balance

theorem high_index : used k S + 1 < S.card := by
  rw [h.size]
  have := h.used_le
  omega

theorem peak :
    enum S (stop k) (used k S) = seq k ∧
    enum S (stop k) (used k S+1) = seq (k+1) := by
  let f := enum S (stop k)
  let t := used k S
  have i := h.high_index
  have z := term_upper h.run ((enum_iff h.within).mpr i)
  have w := term_upper h.run ((enum_iff h.within).mpr (show t < S.card by unfold t;omega))
  rw [Nat.add_right_comm _ 1,h.balance] at z
  unfold t at w
  rw [h.balance] at w
  have next := (pairWindow.ordered h.run.toOrdered).at_rank (stop k)
  rw [← h.used_rank,pair_formula] at next
  have e : seq k + seq (k+1)=(stop k:ℤ)+1 := by
    rw [next_value]
    unfold stop
    omega
  omega

theorem together : Adj S (seq k) (seq (k+1)) := by
  have t := enum_adj h.within h.high_index
  rwa [h.peak.1,h.peak.2] at t

theorem value_after : (stop k:ℤ)+1 ∈ sums S := by
  apply mem_sums.mpr
  refine ⟨_,_,h.together,?_⟩
  rw [next_value]
  unfold stop
  omega

theorem middle_count : (cut S (seq (k+1))).card=used k S+2 := by
  rw [← h.peak.2]
  exact enum_at h.within h.high_index

theorem last_bound {z : ℤ} (p : z ∈ sums S) (le : z ≤ stop k) : z ≤ 3*(k:ℤ) := by
  have v := mem_cut.mpr ⟨p,le⟩
  rw [limited_sums h.within] at v
  obtain ⟨⟨i,rfl⟩,q⟩ := (pairWindow.ordered h.run.toOrdered).terms_mem.mp v
  have l := (pairWindow.ordered h.run.toOrdered).lt_rank.mpr q
  rw [← h.used_rank] at l
  have t := h.high_index
  have a := term_upper h.run ((enum_iff h.within).mpr (show i < S.card by omega))
  have b := term_upper h.run ((enum_iff h.within).mpr (show i+1 < S.card by omega))
  rw [Nat.add_right_comm _ 1] at b
  rw [pair_formula]
  have := next_value (i+errors pairWindow (enum S (stop k)) (stop k))
  have := h.balance
  omega

end Good
end Greedy.Pairs

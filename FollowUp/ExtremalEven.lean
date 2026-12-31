module

public import FollowUp.ExtremalPairs
public import FollowUp.ExtremalAsymptotic

/-!
# Even lengths and the final part of an extremizer

For the pair rule, an optimal set has no unforced omission beyond
the last input of the last standard pair whose sum is in range.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Several Successive Finset
open Thirds (seq)

variable {S : Finset ℤ} {N : ℕ}

def AvoidLengths (L : Set ℕ) (S : Finset ℤ) (N : ℕ) : Prop :=
  ∀ r ∈ L, ∀ p : 2 ≤ r, Satisfies (linear (is_rule p)) S N

theorem even_maximum (L : Set ℕ) (pair : 2 ∈ L) (even : ∀ r ∈ L, r%2=0) (N : ℕ) :
    IsGreatest {m : ℕ | ∃ S : Finset ℤ, S ⊆ Ioc (0:ℤ) N ∧
      AvoidLengths L S N ∧ S.card=m} ((2*N+2)/3) := by
  refine ⟨⟨_,standard.toOrdered.terms_sub N,?_,?_⟩,?_⟩
  · intro r hr p
    exact (linear_valid (LongPair.even_run p (even r hr)).swap (is_rule p) N).satisfies
  · rw [standard.toOrdered.terms_card, standard_rank]
  rintro _ ⟨S,p,h,rfl⟩
  exact pair_bound p ((pair_iff p).mpr (h _ pair le_rfl))

theorem standard_seq : pairWindow.seq = seq := pairWindow.complete.unique standard

def lastInput (N : ℕ) := if N < 3 then 0 else (3*(N/3)+2)/2

theorem pair_support (N : ℕ) : Support pairWindow N (lastInput N) := by
  intro i h
  rw [standard_seq,pair_formula] at h
  rw [standard_seq]
  change seq (i+1) ≤ lastInput N
  change LongPair.pair seq i ≤ N at h
  rw [LongPair.seq_sum] at h
  unfold seq
  unfold lastInput
  split <;> omega

theorem pair_recent (p : S ⊆ Ioc (0:ℤ) N) (h : PairFree S) (l : 0 < N) :
    errors pairWindow (enum S N) N ≤ (2*N+2)/3 - S.card +
      errors pairWindow (enum S N) (lastInput N) := by
  have t := recent (pair_valid p h) le_rfl l (pair_support N)
  rwa [deficit,standard_seq,standard_rank,enum_rank p] at t

theorem pair_tail (p : S ⊆ Ioc (0:ℤ) N) (h : PairFree S)
    (eq : S.card=(2*N+2)/3) :
    exceptions pairWindow (enum S N) (lastInput N) =
      exceptions pairWindow (enum S N) N := by
  by_cases zero : N=0
  · subst N
    rfl
  apply exact_tail (pair_valid p h) _ (by omega) (pair_support N)
  · unfold lastInput
    split <;> omega
  rw [deficit,standard_seq,standard_rank,enum_rank p,eq,Nat.sub_self]

end Greedy.Extremal

module

public import FollowUp.ExtremalLinear
public import FollowUp.ExtremalFinite
public import FollowUp.LengthPrefix

/-!
# Exact maximum with no adjacent pair summing to a member

The property here is stated purely in terms of the finite set, with
ordinary adjacency in its increasing order. No greedy assumption.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Several Successive Finset
open Thirds (seq)

def PairFree (S : Finset ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → y ≤ z) → x+y ∉ S

def pairWindow := linear (is_rule (r:=2) le_rfl)

variable {S : Finset ℤ} {N : ℕ} {a : ℕ → ℤ}

theorem pair_formula (a : ℕ → ℤ) (i : ℕ) : pairWindow.out a i=a i+a (i+1) :=
  LongPair.short_sum a i

theorem pair_valid (p : S ⊆ Ioc (0:ℤ) N) (h : PairFree S) : Valid pairWindow (enum S N) N := by
  have inc := (enum_ordered p).inc
  apply (satisfies_iff p).mp
  intro j hj
  change j+1 < S.card at hj
  rw [pair_formula]
  apply h _ (enum_mem N (by omega)) _ (enum_mem N hj) (inc (by omega))
  intro z hz lt
  have hz' : z ∈ terms (enum S N) N := by rwa [enum_terms p]
  obtain ⟨⟨i,rfl⟩,_⟩ := (enum_ordered p).terms_mem.mp hz'
  exact inc.monotone (inc.lt_iff_lt.mp lt)

theorem Valid.pair_free (p : Valid pairWindow a N) : PairFree (terms a N) := by
  intro x hx y hy lt between mem
  obtain ⟨⟨i,rfl⟩,_⟩ := p.toOrdered.terms_mem.mp hx
  obtain ⟨⟨j,rfl⟩,lo⟩ := p.toOrdered.terms_mem.mp hy
  have le : i+1 ≤ j := p.inc.lt_iff_lt.mp lt
  have e : a (i+1)=a j := by
    apply le_antisymm (p.inc.monotone le)
    exact between _ (p.toOrdered.terms_mem.mpr ⟨⟨i+1,rfl⟩,(p.inc.monotone le).trans lo⟩)
      (p.inc (by omega))
  obtain ⟨⟨k,eq⟩,lim⟩ := p.toOrdered.terms_mem.mp mem
  apply p.avoid k i (eq.trans_le lim)
  rw [pair_formula,e,eq]

theorem pair_iff (p : S ⊆ Ioc (0:ℤ) N) : PairFree S ↔ Satisfies pairWindow S N := by
  rw [satisfies_iff p]
  refine ⟨pair_valid p,fun v => ?_⟩
  have t := v.pair_free
  rwa [enum_terms p] at t

theorem standard : Complete pairWindow seq :=
  linear_complete (LongPair.even_run le_rfl (by decide)) (is_rule le_rfl)

theorem standard_rank (N : ℕ) : rank seq N=(2*N+2)/3 := by
  have e (i : ℕ) : i < rank seq N ↔ i < (2*N+2)/3 := by
    rw [standard.toOrdered.lt_rank]
    unfold seq
    omega
  have := e (rank seq N)
  have := e ((2*N+2)/3)
  omega

theorem standard_set (N : ℕ) :
    terms seq N=(Ioc (0:ℤ) N).filter (fun z => ¬ 3 ∣ z) := by
  ext z
  rw [standard.toOrdered.terms_mem,Thirds.occurs,mem_filter,mem_Ioc]
  tauto

theorem pair_bound (p : S ⊆ Ioc (0:ℤ) N) (h : PairFree S) :
    S.card ≤ (2*N+2)/3 := by
  have t := (optimal (pair_valid p h) standard le_rfl).1
  rwa [enum_rank p,standard_rank] at t

theorem pair_maximum (N : ℕ) :
    IsGreatest {m : ℕ | ∃ S : Finset ℤ, S ⊆ Ioc (0:ℤ) N ∧ PairFree S ∧ S.card=m}
      ((2*N+2)/3) := by
  refine ⟨⟨_,standard.toOrdered.terms_sub N,(standard.valid N).pair_free,?_⟩,?_⟩
  · rw [standard.toOrdered.terms_card,standard_rank]
  rintro _ ⟨S,p,h,rfl⟩
  exact pair_bound p h

end Greedy.Extremal

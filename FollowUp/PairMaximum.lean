module

public import FollowUp.PairProduct

/-!
# Extremal numbers of omissions and the size of the family

The coefficient where all available slots are omissions is a product
of positive integers. The weighted proof also gives an exponential
lower bound for the number of maximizers.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal

noncomputable def most (k : ℕ) : Finset (Finset ℤ) :=
  (models k).filter (fun S => extra k S=width k)

theorem model_iff {k : ℕ} {S : Finset ℤ} : S ∈ models k ↔
    S ⊆ Ioc (0:ℤ) (stop k) ∧ PairFree S ∧
      ∀ T : Finset ℤ, T ⊆ Ioc (0:ℤ) (stop k) → PairFree T → T.card ≤ S.card := by
  rw [mem_models]
  constructor
  · intro h
    refine ⟨h.within,h.valid,fun T p q => ?_⟩
    have := pair_bound p q
    rw [h.size]
    unfold stop at *
    omega
  rintro ⟨p,q,r⟩
  have c := canonical_good k
  have lo := r _ c.within c.valid
  rw [c.size] at lo
  have hi := pair_bound p q
  exact ⟨p,q,by unfold stop at *;omega⟩

theorem most_count (k : ℕ) :
    (most k).card=∏ i ∈ range k, (i+1)^multiplicity k i := by
  have e : (most k).card=poly k (1:ℕ) 0 := by
    unfold poly
    calc
      _ = ∑ _S ∈ most k, (1:ℕ) := by simp
      _ = _ := by
        rw [most,sum_filter]
        apply sum_congr rfl
        intro S p
        have l := (mem_models.mp p).extra_le
        unfold weight
        by_cases t : extra k S=width k
        · simp [t]
        have ne : width k-extra k S ≠ 0 := by omega
        simp [t,zero_pow ne]
  rw [e,poly_product _ _ (le_refl k)]
  simp

theorem maximum_extra (k : ℕ) :
    IsGreatest {m | ∃ S, S ∈ models k ∧ extra k S=m} (width k) := by
  have p : 0 < (most k).card := by
    rw [most_count]
    exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Nat.succ_ne_zero i))
  obtain ⟨S,u⟩ := card_pos.mp p
  refine ⟨⟨S,mem_filter.mp u⟩,?_⟩
  rintro _ ⟨T,t,rfl⟩
  exact (mem_models.mp t).extra_le

theorem poly_bound (k b : ℕ) (p : 1 ≤ b) : 2^width k ≤ poly k 1 b := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    rcases lt_or_ge k 2 with l|l
    · rw [poly_base _ _ l,show width k=0 by unfold width;omega,pow_zero]
    have h := ih (smaller k) (by unfold smaller;omega) (1+b) (by omega)
    have v : width (smaller k) ≤ width k := by unfold smaller width;omega
    rw [poly_rec _ _ l]
    have t := Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ 1+b by omega)
      (width k-width (smaller k))) h
    rwa [← pow_add,Nat.sub_add_cancel v] at t

theorem large_family (k : ℕ) : 2^width k ≤ (models k).card := by
  rw [cardinal]
  exact poly_bound _ _ le_rfl

end Greedy.Pairs

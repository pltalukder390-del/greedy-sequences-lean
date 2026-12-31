module

public import FollowUp.RateThreshold

/-!
# A computable extremum and the integral Cauchy modulus
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def boundedFree (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m ∈ range (N+2), ∀ n ∈ range (N+2),
    2 ≤ (Icc m n ∩ A).card → (∑ a ∈ Icc m n ∩ A, a) ∉ A

instance (N : ℕ) (A : Finset ℕ) : Decidable (boundedFree N A) := by
  unfold boundedFree
  infer_instance

def candidates (N : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 N).powerset.filter (boundedFree N)

theorem mem_candidates {N : ℕ} {A : Finset ℕ} :
    A ∈ candidates N ↔ A ⊆ Icc 1 N ∧ ConsecutiveSumFree A := by
  rw [candidates, mem_filter, mem_powerset]
  constructor
  · rintro ⟨sub,pass⟩
    refine ⟨sub,?_⟩
    intro m n
    have clip : Icc (min m (N+1)) (min n (N+1)) ∩ A = Icc m n ∩ A := by
      ext a
      simp only [mem_inter, mem_Icc]
      by_cases h : a ∈ A
      · have r := (mem_Icc.mp (sub h)).2
        simp only [h, and_true]
        omega
      · simp [h]
    have h := pass (min m (N+1)) (mem_range.mpr (by omega))
      (min n (N+1)) (mem_range.mpr (by omega))
    rw [clip] at h
    exact h
  · exact fun ⟨sub,h⟩ => ⟨sub,fun m _ n _ => h m n⟩

def optimum (N : ℕ) : ℕ := (candidates N).sup Finset.card

theorem maximizer (N : ℕ) :
    ∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧ optimum N = A.card := by
  have ne : (candidates N).Nonempty :=
    ⟨∅, mem_candidates.mpr ⟨empty_subset _,by simp [ConsecutiveSumFree]⟩⟩
  obtain ⟨A,hA,c⟩ := exists_mem_eq_sup _ ne Finset.card
  obtain ⟨sub,free⟩ := mem_candidates.mp hA
  exact ⟨A,sub,free,c⟩

theorem card_le_optimum {N : ℕ} {A : Finset ℕ} (sub : A ⊆ Icc 1 N)
    (free : ConsecutiveSumFree A) : A.card ≤ optimum N :=
  Finset.le_sup (f:=Finset.card) (mem_candidates.mpr ⟨sub,free⟩)

theorem optimum_le (N : ℕ) : optimum N ≤ N := by
  obtain ⟨A,h,_,c⟩ := maximizer N
  rw [c]
  simpa using card_le_card h

theorem modulus {n N M : ℕ} (hn : 2 ≤ n) (bn : cutoff n ≤ N) (bm : cutoff n ≤ M) :
    2^n*M*optimum N ≤ 2^n*N*optimum M + 15*N*M := by
  obtain ⟨A,sub,h,c⟩ := maximizer N
  obtain ⟨D,d,v,l⟩ := transfer hn bn bm sub h
  rw [c]
  exact l.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_optimum d v)) _)

theorem index_lt_cutoff {n : ℕ} (hn : 2 ≤ n) : n < cutoff n := by
  have p := Nat.pow_pos (n:=3) (by omega : 0 < n)
  have s : 1 ≤ 100*n^3 := by omega
  have u := Nat.mul_le_mul_right (2^n) s
  rw [Nat.one_mul] at u
  exact Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_two_pow_self.le.trans u))

theorem cutoff_bracket {N : ℕ} (h : cutoff 2 ≤ N) :
    ∃ n, 2 ≤ n ∧ cutoff n ≤ N ∧ N < cutoff (n+1) := by
  let P := fun m => cutoff m ≤ N
  have b := (index_lt_cutoff (le_refl 2)).le.trans h
  let n := Nat.findGreatest P N
  have lo : 2 ≤ n := Nat.le_findGreatest b (show P 2 from h)
  have mid : cutoff n ≤ N := Nat.findGreatest_spec b (show P 2 from h)
  have next : n+1 ≤ N := (index_lt_cutoff lo).trans_le mid
  exact ⟨n,lo,mid,lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) (n:=N) (k:=n+1) (Nat.lt_succ_self n) next)⟩

end Greedy.Rates

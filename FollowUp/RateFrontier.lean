module

public import FollowUp.RateCuts

/-!
# Propagation of violations across a bounded interval

Each cut has at most K² possible witnesses. A newly rejected term
exceeds the earlier omission it straddles by more than M/K, so it is
enough to count K generations. This coarse bound keeps the argument
entirely integral.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

noncomputable def arising (A : Finset ℕ) (K : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (Icc 1 K).biUnion (fun k => descendants A I k)

noncomputable def frontier (A : Finset ℕ) (K : ℕ) (I : Finset ℕ) : ℕ → Finset ℕ
  | 0 => I
  | t+1 => I ∪ arising A K (frontier A K I t)

theorem initial {A I : Finset ℕ} {K : ℕ} (t : ℕ) : I ⊆ frontier A K I t := by
  cases t with
  | zero => exact Subset.rfl
  | succ t => rw [frontier]; exact subset_union_left

theorem arises {A B I : Finset ℕ} {K c : ℕ} (hc : c ∈ I) (hb : Block A B)
    (cut : Crosses B c) (len : B.card ∈ Icc 1 K) : total B ∈ arising A K I :=
  mem_biUnion.mpr ⟨B.card,len,mem_biUnion.mpr ⟨c,hc,across_has hb cut rfl⟩⟩

theorem arising_bound (A : Finset ℕ) (K : ℕ) (I : Finset ℕ) :
    (arising A K I).card ≤ I.card*K^2 := by
  unfold arising
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _i ∈ Icc 1 K, I.card*K := by
      apply sum_le_sum
      intro i hi
      have := (mem_Icc.mp hi).2
      exact (descendants_bound A I i).trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by simp [Nat.card_Icc]; ring

theorem frontier_bound (A : Finset ℕ) (K : ℕ) (I : Finset ℕ) (t : ℕ) :
    (frontier A K I t).card ≤ I.card*(1+K^2)^t := by
  induction t with
  | zero => simp [frontier]
  | succ t ih =>
    rw [frontier]
    apply le_trans (card_union_le _ _)
    let J := frontier A K I t
    calc
      _ ≤ J.card+J.card*K^2 :=
        Nat.add_le_add (card_le_card (initial t)) (arising_bound A K J)
      _ = J.card*(1+K^2) := by ring
      _ ≤ _ := by rw [Nat.pow_succ _ t,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

theorem term_range {M K : ℕ} {B : Finset ℕ} (sub : B ⊆ arena K M)
    (hk : 2 ≤ B.card) (hz : total B ≤ M) : B.card ∈ Icc 1 K := by
  have pos : B.Nonempty := card_pos.mp (by omega)
  have h := total_low (a := M) (b := K) pos (fun _ hx => (mem_arena.mp (sub hx)).2)
  have lt : B.card < K := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h (Nat.mul_le_mul_left K hz))
  exact mem_Icc.mpr ⟨by omega,lt.le⟩

theorem straddle_cost {M K c : ℕ} {B : Finset ℕ} (sub : B ⊆ arena K M)
    (cross : Crosses B c) : K*c+M < K*total B := by
  obtain ⟨⟨x,hx,l⟩,y,hy,r⟩ := cross
  have hm := (mem_arena.mp (sub hx)).2
  have ne : y ≠ x := by omega
  have le : y ≤ ∑ z ∈ B.erase x, z :=
    single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hy⟩)
  have sc : c+x ≤ total B := by
    rw [total,← add_sum_erase B (fun z => z) hx]
    omega
  have a := Nat.mul_le_mul_left K sc
  rw [Nat.mul_add] at a
  omega

end Greedy.Rates

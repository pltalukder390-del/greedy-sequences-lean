module

public import FollowUp.HarmonicDemand

/-!
# The last two incomplete blocks and signed prefix bounds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

def indices (a : Stream) (N : ℕ) :=
  (range (N+1)).filter fun i => a i ≤ N

variable {a : Stream} {i N k : ℕ} {d : Sheet} {b : Margin}

theorem mem_indices : i ∈ indices a N ↔ a i ≤ N := by
  have t : i ≤ a i := a.inc.id_le i
  simp only [indices,mem_filter,mem_range]
  omega

theorem index_sum (a : Stream) (N : ℕ) (f : ℕ → ℤ)
    (support : ∀ n, ¬a.has n → f n = 0) :
    zsum f N = ∑ i ∈ indices a N, f (a i) := by
  rw [← sum_image (f := f) (g := a.val) a.inc.injective.injOn]
  symm
  apply sum_subset
  · intro n h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_Ioc.mpr ⟨a.pos j,mem_indices.mp hj⟩
  · intro n hn h
    apply support
    rintro ⟨j,rfl⟩
    exact h (mem_image.mpr ⟨j,mem_indices.mpr (mem_Ioc.mp hn).2,rfl⟩)

theorem subset_indices (a : Stream) (hk : k = 2 ∨ k = 3) (N : ℕ) :
    indices (a.series k) (k*N) ⊆ indices a N := by
  intro i h
  have t := (a.between hk i).1.trans (mem_indices.mp h)
  exact mem_indices.mpr (Nat.le_of_mul_le_mul_left t (by omega))

theorem shortfall (a : Stream) (hk : k = 2 ∨ k = 3) (N : ℕ) :
    (indices a N \ indices (a.series k) (k*N)).card ≤ k-1 := by
  let S := indices a N \ indices (a.series k) (k*N)
  by_cases h : S.Nonempty
  · let m := S.min' h
    have hm : m ∈ S := S.min'_mem h
    have u : k*N < a.series k m := Nat.lt_of_not_ge (fun g =>
      (mem_sdiff.mp hm).2 (mem_indices.mpr g))
    have l : N < a (m+(k-1)) := by
      by_contra! bad
      exact (Nat.not_lt_of_le ((a.between hk m).2.trans (Nat.mul_le_mul_left k bad))) u
    have sub : S ⊆ Ico m (m+(k-1)) := by
      intro i hi
      have e := mem_indices.mp (mem_sdiff.mp hi).1
      exact mem_Ico.mpr ⟨S.min'_le _ hi,a.inc.lt_iff_lt.mp (e.trans_lt l)⟩
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card sub
  · change S.card ≤ k-1
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem incoming_bound (ok : Sound d b) (hf : a.Free) (hk : k = 2 ∨ k = 3) (n : ℕ) :
    |d.incoming a k n| ≤ b.B := (actual ok hf hk n).2.1

theorem transmit_sum (ok : Sound d b) (hf : a.Free) (hk : k = 2 ∨ k = 3) (N : ℕ) :
    zsum (d.outgoing a k) N ≤ zsum (d.incoming a k) (k*N) + ↑(k-1) * b.B := by
  have h₁ (n : ℕ) (no : ¬a.has n) : d.outgoing a k n = 0 := by
    rw [Sheet.outgoing,Sheet.send,ite_eq_right (fun h => no ((zero_clip ok.width).mp h))]
  have h₂ (n : ℕ) (no : ¬(a.series k).has n) : d.incoming a k n = 0 := by
    rw [Sheet.incoming,Sheet.receive,ite_eq_right (fun h => no ((zero_clip ok.width).mp h))]
  rw [index_sum _ _ _ h₁,index_sum _ _ _ h₂]
  let f := fun i => d.incoming a k (a.series k i)
  let T := indices (a.series k) (k*N)
  let U := indices a N
  have g : ∑ i ∈ U \ T, f i ≤ (↑(k-1):ℤ) * b.B := by
    calc
      _ ≤ ∑ _i ∈ U \ T, b.B := sum_le_sum (fun i _ => (le_abs_self _).trans
        (incoming_bound ok hf hk (a.series k i)))
      _ = ((U \ T).card:ℤ) * b.B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shortfall a hk N) ok.phiBound
  calc
    _ ≤ ∑ i ∈ U, f i := sum_le_sum fun i _ => transmitted ok a hk i
    _ = (∑ i ∈ T, f i) + ∑ i ∈ U \ T, f i := by
      rw [add_comm,sum_sdiff (subset_indices a hk N)]
    _ ≤ _ := add_le_add_right g _

end Greedy.Harmonic

module

public import FollowUp.RateAward

/-!
# Interior points of a source interval

A margin of 2N/K at the lower end and N/K at the upper end absorbs
the remainders created by two different integer grids.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def large (K G W N : ℕ) : Prop := 4*K*(G*G*W) ≤ N

theorem large.grid {K G W N : ℕ} (h : large K G W N) : K*(G*G*W) ≤ N := by
  have q : 4*(K*(G*G*W)) ≤ N := by rw [← Nat.mul_assoc]; exact h
  omega

theorem large.margin {K G W N g : ℕ} (h : large K G W N)
    (pg : 0 < g) (ug : g ≤ G) : 4*K*(g*W) ≤ N := by
  have limb : g ≤ G*G := by
    have q := Nat.mul_le_mul_left G (show 1 ≤ G by omega)
    rw [mul_one] at q
    omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W limb)) h

theorem large.le {K G W N : ℕ} (h : large K G W N) (pg : 0 < G) (pw : 0 < W) :
    K ≤ N := by
  have p : 1 ≤ G*G*W := Nat.mul_pos (Nat.mul_pos pg pg) pw
  have := Nat.mul_le_mul_left K p
  have := h.grid
  rw [mul_one] at *
  omega

def inner (A : Finset ℕ) (K N : ℕ) : Finset ℕ :=
  A.filter (fun i => 2*N ≤ K*i ∧ K*i+N ≤ K*N)

theorem mem_inner {A : Finset ℕ} {i K N : ℕ} : i ∈ inner A K N ↔
    i ∈ A ∧ 2*N ≤ K*i ∧ K*i+N ≤ K*N := mem_filter

theorem inner_loss {A : Finset ℕ} {K N : ℕ} (sub : A ⊆ Icc 1 N)
    (pk : 0 < K) (le : K ≤ N) :
    K*A.card ≤ K*(inner A K N).card + 4*N := by
  let lo := Icc 1 (2*N/K)
  let hi := Icc (N-N/K) N
  have h : A ⊆ inner A K N ∪ (lo ∪ hi) := by
    intro i h
    obtain ⟨li,ui⟩ := mem_Icc.mp (sub h)
    rw [mem_union,mem_union,mem_inner]
    by_cases a : 2*N ≤ K*i
    · by_cases b : K*i+N ≤ K*N
      · exact Or.inl ⟨h,a,b⟩
      have e : N-i ≤ N/K := by
        rw [Nat.le_div_iff_mul_le pk,Nat.mul_comm _ K,Nat.mul_sub]
        omega
      exact Or.inr (Or.inr (mem_Icc.mpr ⟨by omega,ui⟩))
    have e : i ≤ 2*N/K := by
      rw [Nat.le_div_iff_mul_le pk,Nat.mul_comm i]
      omega
    exact Or.inr (Or.inl (mem_Icc.mpr ⟨li,e⟩))
  have l : K*lo.card ≤ 2*N := by
    simp only [lo,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  have r : K*hi.card ≤ N+K := by
    have bnd : hi.card ≤ N/K+1 := by unfold hi; rw [Nat.card_Icc]; generalize N/K = d; omega
    apply le_trans (Nat.mul_le_mul_left _ bnd)
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have p := (card_le_card h).trans (card_union_le _ _)
  have q := le_trans p (Nat.add_le_add_left (card_union_le lo hi) _)
  have m := Nat.mul_le_mul_left K q
  rw [Nat.mul_add,Nat.mul_add K lo.card] at m
  omega

end Greedy.Rates

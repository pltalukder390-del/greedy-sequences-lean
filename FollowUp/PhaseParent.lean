module

public import FollowUp.PhaseWindow
public import FollowUp.PhaseDescent

/-!
# A partition into blocks and their exact height minima
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem after_parent (i : ℕ) : i<opening L a i := by
  cases i with
  | zero => exact (by decide : 0<12)
  | succ i =>
    have e := (arrive r i).2.2
    have b0 := b_low r i
    rw [opening]
    unfold lastIdx span
    split <;> omega

theorem block (l : 12≤j) :
    ∃ i, opening L a i≤j ∧ j<lastIdx L a i := by
  classical
  have ex : ∃ i, j<lastIdx L a i := ⟨j,by
    have := after_parent r (j+1)
    rw [opening] at this
    omega⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  cases eq : Nat.find ex with
  | zero => exact l
  | succ i =>
    have := Nat.find_min ex (show i<Nat.find ex by omega)
    rw [opening]
    exact le_of_not_gt this

theorem inside (i : ℕ) :
    opening L a i≤J L a i ∧ J L a i<lastIdx L a i := by
  obtain ⟨p,c,t,e⟩ := resting r i
  rw [e] at c
  have f := r.inc.injective (e.trans (idle r p t c).2.symm)
  have u := twice_J r i
  have v := (arrive r i).2.2
  unfold lastIdx span
  split <;> omega

theorem block_minimum (lo : opening L a i≤j) (hi : j<lastIdx L a i) :
    height L a (J L a i)≤height L a j := by
  by_cases q : entry L a i≤j
  · exact minimum r q hi
  have e := resting_height r lo (le_of_not_ge q)
  have v := minimum r (le_refl (entry L a i)) (by unfold lastIdx span; split <;> omega)
  omega

theorem reach (hi : j<lastIdx L a i) :
    a j+5≤(10*(L:ℤ))*(a i+5) := by
  have q := r.inc hi
  have v := (leave r i).2
  have t := mul_le_mul_of_nonneg_left (gaps r i) (Int.natCast_nonneg L)
  unfold mark b at v
  split at v <;> linarith

theorem parent (l : 12≤j) :
    ∃ i, i<j ∧ a j+5≤(10*(L:ℤ))*(a i+5) ∧
      3*height L a i+shift L (i%2)≤2*height L a j := by
  obtain ⟨i,lo,hi⟩ := block r l
  refine ⟨i,lt_of_lt_of_le (after_parent r i) lo,reach r hi,?_⟩
  rw [← recurrence r]
  exact mul_le_mul_of_nonneg_left (block_minimum r lo hi) (by decide)

end Greedy.Switch.Phase

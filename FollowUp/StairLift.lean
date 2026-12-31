module

public import FollowUp.StairNonautomatic

/-!
# Expanding a gap twice and controlling the new index
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def padding (s d c : ℕ) := s*(s+c+1+d)+c+1
def amplify (s d g : ℕ) := s*(g-2-d)+2

variable {s d c i j k m r : ℕ} {a b : ℕ → ℕ}

theorem Run.forward_rank (h : Run s d c b a) (l : m < s*i+s)
    (p : a k = holes s b a m + 1) (v : Block a k (r+d))
    (q : a j < holes s b a (s*k)) : j ≤ s*s*i+padding s d c := by
  have e := h.partition.rise (show m < m+1 by omega)
  have u : a k ≤ k+(m+1)+c+1 := h.partition.high le_rfl (by omega)
  have g := h.partition.low q.le le_rfl
  have t := (h.head_bounds k).2
  rw [v d (by omega)] at t
  have b := Nat.mul_le_mul_left s (show a k+d ≤ k+(s*i+s+c+1+d) by omega)
  unfold padding
  linarith only [b,g,t]

theorem Run.lift_gap (h : Run s d c b a) (late : c < a i) (big : d+2 ≤ gap a i) :
    ∃ j, i < j ∧ j ≤ s*s*i + padding s d c ∧ amplify s d (gap a i) ≤ gap a j := by
  obtain ⟨u,l,e⟩ := h.zero
  have v := h.after i (by omega) u
  have eq := h.copy i l
  rw [e,Nat.add_zero] at eq
  obtain ⟨k,bk,f⟩ := h.partition.swap.between
    (show c ≤ holes s b a (s*i+u) by omega) (by omega)
  rw [eq] at f
  let r := gap a i-2-d
  have a0 : a i < a k := by omega
  have t := h.inc.lt_iff_lt.mp a0
  have cover : Block a k (r+d) := by
    have : r+d = gap a i-2 := by unfold r; omega
    rwa [this]
  have block := h.expand cover
  have rise : a k < holes s b a (s*k) := by
    have h' := h.after k (by omega) 0
    rwa [Nat.add_zero] at h'
  have z := h.inc.monotone (Nat.zero_le k)
  obtain ⟨j,q,hi,g⟩ := h.partition.swap.around block (by omega) (by omega)
  have inx := h.inc.lt_iff_lt.mp (show a k < a (j+1) by omega)
  exact ⟨j,by omega,h.forward_rank (i := i) (m := s*i+u) (by omega) bk cover q,g⟩

end Greedy.Stair

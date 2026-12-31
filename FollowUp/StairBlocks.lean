module

public import FollowUp.StairRank

/-!
# Moving between gaps and strings of consecutive values
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

/-- A block of r+1 consecutive terms starting at index k. -/
def Block (a : ℕ → ℕ) (k r : ℕ) : Prop := ∀ t ≤ r, a (k+t) = a k + t

variable {a z : ℕ → ℕ} {c i j k r t u : ℕ}

theorem Block.step (h : Block a k r) (l : t < r) : gap a (k+t) = 1 := by
  rw [gap,Nat.add_assoc,h (t+1) (by omega),h t (by omega)]
  omega

theorem Block.of_steps (inc : StrictMono a)
    (h : ∀ t < r, gap a (k+t) = 1) : Block a k r := by
  intro t l
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,← gap_add inc,h t (by omega),ih (by omega)]
    omega

theorem Block.part (h : Block a k r) (l : u+t ≤ r) : Block a (k+u) t := by
  intro m g
  rw [Nat.add_assoc,h (u+m) (by omega),h u (by omega),Nat.add_assoc]

theorem Block.of_hits (inc : StrictMono a) (h : ∀ t ≤ r, Hit a (a k+t)) : Block a k r := by
  intro t l
  induction t with
  | zero => simp
  | succ t ih =>
    have p := ih (by omega)
    obtain ⟨i,e⟩ := h (t+1) l
    have s := inc (show k+t < k+t+1 by omega)
    have g := inc.lt_iff_lt.mp (show a (k+t) < a i by omega)
    have := inc.monotone (show k+t+1 ≤ i by omega)
    rw [← Nat.add_assoc]
    omega

theorem Partition.between (p : Partition c a z) (l : c ≤ a i) (g : 2 ≤ gap a i) :
    ∃ k, z k = a i+1 ∧ Block z k (gap a i-2) := by
  have cover (x : ℕ) (b : a i < x) (e : x < a (i+1)) : Hit z x :=
    (p.swap.full _ (by omega)).mpr (no_term p.inc b e)
  have r := gap_add p.inc i
  obtain ⟨k,h⟩ := cover (a i+1) (by omega) (by omega)
  refine ⟨k,h,Block.of_hits p.rise ?_⟩
  intro t e
  exact cover _ (by omega) (by omega)

theorem Partition.around (p : Partition c a z) (h : Block a k r)
    (hi : z 0 < a k) (big : c < a k) :
    ∃ j, z j < a k ∧ a k+r < z (j+1) ∧ r+2 ≤ gap z j := by
  obtain ⟨j,b,g⟩ := before p.rise hi
  have u : a k+r < z (j+1) := by
    by_contra! e
    have v := h (z (j+1)-a k) (by omega)
    have := p.exclusive (x := z (j+1)) ⟨_,v.trans (by omega)⟩ ⟨_,rfl⟩
    omega
  exact ⟨j,b,u,by unfold gap; omega⟩

theorem Partition.early (p : Partition c a z) (h : Block a k r)
    (e : a k ≤ z (c+1)) : r < z (c+1) := by
  have l := start_le p.rise (c+1)
  by_contra! b
  have v := h (z (c+1)-a k) (by omega)
  have := p.exclusive (x := z (c+1)) ⟨_,v.trans (by omega)⟩ ⟨_,rfl⟩
  omega

end Greedy.Stair

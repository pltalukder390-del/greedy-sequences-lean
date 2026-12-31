module

public import FollowUp.SuccessiveCoverage

/-!
# Consecutive long windows on opposite sides of zero

At a crossing of zero by the long sums, the sum of the shared terms
cannot vanish. Reverse indices and signs if that sum is negative.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Finset

variable {r : ℕ} {b : ℤ → ℤ} {k : ℤ}

theorem straddle {f : ℤ → ℤ} (inc : StrictMono f) (x : ℤ) :
    ∃ i, f i ≤ x ∧ x < f (i+1) := by
  suffices q : ∀ y : ℤ, ∃ i, f i ≤ f 0+y ∧ f 0+y < f (i+1) by
    simpa using q (x-f 0)
  intro y
  induction y using Int.induction_on with
  | zero => exact ⟨0,by simp,by simpa using inc (show (0:ℤ) < 1 by decide)⟩
  | succ i ih =>
    obtain ⟨t,a,z⟩ := ih
    by_cases low : f 0+(i+1) < f (t+1)
    · exact ⟨t,by omega,low⟩
    have := inc (show t+1 < t+1+1 by omega)
    exact ⟨t+1,by omega,by omega⟩
  | pred i ih =>
    obtain ⟨t,a,z⟩ := ih
    by_cases low : f t ≤ f 0+(-i-1)
    · exact ⟨t,low,by omega⟩
    have := inc (show t-1 < t by omega)
    exact ⟨t-1,by omega,by rw [sub_add_cancel]; omega⟩

structure Crossing (r : ℕ) (b : ℤ → ℤ) (k : ℤ) : Prop extends System r b where
  low : win (r+1) b k ≤ 0
  high : 0 ≤ win (r+1) b (k+1)
  middle : 0 < win r b (k+1)

theorem System.orient (p : System r b) :
    ∃ c k, (c=b ∨ c=rev b) ∧ Crossing r c k := by
  obtain ⟨k,l,h⟩ := straddle (ordered p.inc (show 0 < r+1 by omega)) 0
  have nz : win r b (k+1) ≠ 0 := by
    intro v
    exact p.avoid' k k (by rw [win_first,v,add_zero])
  rcases lt_or_gt_of_ne nz with n|n
  · refine ⟨rev b,-k-r-1,Or.inr rfl,p.reverse,?_,?_,?_⟩
    · rw [mirror,show 1-(-k-r-1)-↑(r+1:ℕ)=k+1 by omega]
      omega
    · rw [mirror,show 1-(-k-r-1+1)-↑(r+1:ℕ)=k by omega]
      omega
    rw [mirror,show 1-(-k-r-1+1)-r=k+1 by omega]
    omega
  exact ⟨b,k,Or.inl rfl,p,l,h.le,n⟩

theorem last_pos (inc : StrictMono b) (u : 0 < win r b k) :
    0 < b (k+r-1) := by
  by_contra! t
  have v : win r b k ≤ 0 := by
    apply sum_nonpos
    intro i hi
    exact (inc.monotone (show k+i ≤ k+r-1 by have := mem_range.mp hi; omega)).trans t
  omega

namespace Crossing

variable (p : Crossing r b k)
include p

theorem sum_le : win r b (k+1) ≤ -b k := by
  have h := p.low
  rw [win_first] at h
  omega

theorem last : 0 < b (k+r) := by
  have v := last_pos p.inc p.middle
  rwa [show k+1+r-1=k+r by omega] at v

theorem unequal : b (k+r) ≠ win r b (k+1) := (p.avoid _ _).symm

theorem small_first (small : win r b (k+1) < b (k+r)) : b (k+1) ≤ 0 := by
  by_contra! pos
  have h : 0 ≤ win (r-1) b (k+1) := by
    apply sum_nonneg
    intro i _
    exact (pos.trans_le (p.inc.monotone (show k+1 ≤ k+1+i by omega))).le
  have hr := p.size
  have u := win_last (r-1) b (k+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),show k+1+↑(r-1:ℕ)=k+r by omega] at u
  omega

theorem penultimate (large : b (k+r) < win r b (k+1)) : 0 < b (k+r-1) := by
  have hr := p.size
  have u := win_last (r-1) b (k+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),show k+1+↑(r-1:ℕ)=k+r by omega] at u
  have q := last_pos p.inc (show 0 < win (r-1) b (k+1) by omega)
  rwa [show k+1+↑(r-1:ℕ)-1=k+r-1 by omega] at q

end Crossing
end Greedy.Successive

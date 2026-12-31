module

public import FollowUp.StairPair

/-!
# Backward propagation for every pair of consecutive lags
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d h i j k r : ℕ} {a : ℕ → ℕ}

/-- Every block of 2d+1 successive hole steps reads exactly the same
number of consecutive input steps, in an order depending on the parity. -/
theorem Run.pair_block (u : Run 2 d h (pair d) a) (j : ℕ)
    (v : Block (holes 2 (pair d) a) j r) (wide : 2*d+1 ≤ r) :
    Block a (j/2) (2*d+1) := by
  apply Block.of_steps u.inc
  intro t l
  by_cases low : t < d+j%2
  · rw [← u.pair_odd]
    exact v.inside (by omega) (by omega)
  have e : j/2+t = j/2+(t-d)+d := by omega
  rw [e,← u.pair_even]
  exact v.inside (by omega) (by omega)

theorem Run.pair_descent (u : Run 2 d h (pair d) a) (o : a 0 = h)
    (p : 0 < h) (small : h ≤ d+1) (big : 2*d+2 < gap a i) :
    ∃ j < i, 2*d+2 < gap a j := by
  have m := u.inc.monotone (Nat.zero_le i)
  obtain ⟨l,e,v⟩ := u.partition.between (show h ≤ a i by omega) (by omega)
  have w := u.pair_block l v (by omega)
  have first := u.pair_first o p
  have before := u.inc.monotone (Nat.zero_le (l/2))
  have late : holes 2 (pair d) a 0 < a (l/2) := by
    by_contra! bad
    let z := holes 2 (pair d) a 0
    have le : z-a (l/2) ≤ 2*d+1 := by unfold z; omega
    have f := w _ le
    have nz := u.partition.exclusive (x := z) ⟨_,f.trans (by unfold z; omega)⟩ ⟨0,rfl⟩
    unfold z at nz
    omega
  obtain ⟨k,g,_,len⟩ := u.partition.around w late (by omega)
  rw [u.back] at len
  have base := u.source_below (by omega) k
  have jump := u.source_below (by omega) l
  have lower := u.inc.monotone (show l/2 ≤ l/2+pair d (l%2) by omega)
  refine ⟨k/2+pair d (k%2),u.inc.lt_iff_lt.mp ?_,by omega⟩
  omega

theorem Run.pair_upper (u : Run 2 d h (pair d) a) (o : a 0 = h)
    (p : 0 < h) (small : h ≤ d+1) (i : ℕ) : gap a i ≤ 2*d+2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra! bad
    obtain ⟨j,l,g⟩ := u.pair_descent o p small bad
    exact g.not_ge (ih j l)

theorem Run.pair_iff (u : Run 2 d h (pair d) a) (o : a 0 = h) (p : 0 < h) :
    Bounded a ↔ h ≤ d+1 := by
  refine ⟨?_,fun b => ⟨_,u.pair_upper o p b⟩⟩
  intro bd
  by_contra! bad
  apply u.unbounded _ bd
  apply u.weight_escape o
  rw [pair_weight,pair_critical]
  omega

theorem pair_classification (d h : ℕ) (p : 0 < h) :
    let a := fromStart 2 (pair d) h
    (Bounded a ↔ h ≤ d+1) ∧ (Automatic 2 (Hit a) ↔ h ≤ d+1) ∧
      (d+1 < h → RootPeaks a ∧ ∀ q, ¬Automatic q (Hit a)) := by
  have u := fromStart_run (pair_shape d) p
  have t := u.pair_iff rfl p
  refine ⟨t,u.automatic_iff.trans t,fun g => ?_⟩
  have v := mt t.mp g.not_ge
  exact ⟨u.peak_order v,u.no_base v⟩

end Greedy.Stair

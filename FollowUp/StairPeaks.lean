module

public import FollowUp.StairChain

/-!
# The running maximum on the unbounded branch has square-root order
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d c n m i : ℕ} {a b : ℕ → ℕ}

theorem bracket (hs : 2 ≤ s) (pos : 0 < m) (l : m ≤ n) :
    ∃ k : ℕ, (s^k)^2*m ≤ n ∧ n < (s^(k+1))^2*m := by
  have ht : ∃ k : ℕ, n < (s^k)^2*m := by
    have h := large_width hs n
    have g := Nat.le_mul_of_pos_right (s^n) (show 0 < s^n by omega)
    exact ⟨n,h.trans_le (g.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ pos))⟩
  let k := Nat.find ht
  have e : n < (s^k)^2*m := Nat.find_spec ht
  have ne : k ≠ 0 := by intro u; simp [u] at e; omega
  refine ⟨k-1,le_of_not_gt (Nat.find_min ht (show k-1 < k by omega)),?_⟩
  rwa [show k-1+1=k by omega]

theorem Run.peak_lower (h : Run s d c b a) (l : c < a i)
    (u : Surplus s d 1 (gap a i)) (n : ℕ) (r : i+padding s d c ≤ n) :
    ∃ j ≤ n, n < (s^2*(s-1)^2*(i+padding s d c))*gap a j ^ 2 := by
  obtain ⟨k,t,w⟩ := bracket h.size (show 0 < i+padding s d c by unfold padding; omega) r
  obtain ⟨j,_,q,e⟩ := h.chain l u k
  have grow : s^k ≤ (s-1)*gap a j := by unfold Surplus at e; omega
  refine ⟨j,by omega,w.trans_le ?_⟩
  rw [pow_succ' s k,mul_pow]
  have b := Nat.mul_le_mul_right (i+padding s d c)
      (Nat.mul_le_mul_left (s^2) (Nat.pow_le_pow_left grow 2))
  exact b.trans_eq (by ring)

/-- On a tail of N, the square of the largest gap through index N is
bounded above and below by positive constant multiples of N. -/
def RootPeaks (a : ℕ → ℕ) : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, (∀ i ≤ n, gap a i ^ 2 ≤ K*n) ∧ (∃ j ≤ n, n < K*gap a j ^ 2)

theorem Run.peak_order (h : Run s d c b a) (u : ¬Bounded a) : RootPeaks a := by
  obtain ⟨i,l,v⟩ := h.unbounded_iff.mp u
  obtain ⟨K,q⟩ := h.quadratic
  let N := i+padding s d c
  let R := s^2*(s-1)^2*N
  refine ⟨max (K*2) R,N,?_⟩
  intro n nn
  have pos : 0 < n := by unfold N padding at nn; omega
  constructor
  · intro j e
    exact (q j).trans ((Nat.mul_le_mul_left K (show j+1 ≤ 2*n by omega)).trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_left _ _)))
  obtain ⟨j,g,m⟩ := h.peak_lower l v n nn
  exact ⟨j,g,m.trans_le (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

theorem Run.dichotomy (h : Run s d c b a) :
    (Bounded a ∧ ¬Escape s d c a) ∨
    (Escape s d c a ∧ RootPeaks a ∧ ∀ q : ℕ, ¬Automatic q (Hit a)) := by
  by_cases g : Bounded a
  · exact Or.inl ⟨g,fun u => h.unbounded u g⟩
  exact Or.inr ⟨h.unbounded_iff.mp g,h.peak_order g,h.no_base g⟩

end Greedy.Stair

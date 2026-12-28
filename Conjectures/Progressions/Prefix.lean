module

public import Conjectures.Progressions.Inverse

/-!
# Computing a seed by the inverse relation

After n+1 terms are known, rank (eta n) is the next threshold. It
decides whether to increment by one or by two. None of the earlier
terms need to be searched again.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP.Shape

variable {P : Shape} {a b : ℕ → ℤ}

/-- After the initial window the next test reads only known entries. -/
theorem threshold_past (h : P.form.Run a) {n : ℕ} (hn : P.width ≤ n) :
    eta a n + P.width ≤ n := by
  by_cases he : eta a n = 0
  · omega
  have hl := (inverse h n (eta a n-1)).mp (by omega)
  have := rank_lb h (eta a n-1)
  omega

def next (P : Shape) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n < P.width then (n : ℤ)+2
  else if P.rank a (eta a n) ≤ (n : ℤ)+1 then a n + 2 else a n + 1

theorem next_eq (h : P.form.Run a) {n : ℕ} (he : ∀ i ≤ n, b i = a i) :
    P.next b n = a (n+1) := by
  have h1 := eta_eq h n
  have h2 := eta_eq h (n+1)
  rw [next]
  split
  next hn =>
    have := inverse h (n+1) 0
    have := rank_lb h 0
    omega
  next hn =>
    have hv : P.rank b (eta a n) = P.rank a (eta a n) := by
      rw [rank,rank,value,value]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hj' : j*P.d ≤ P.width :=
        Nat.mul_le_mul_right _ (show j ≤ P.s-1 by have := mem_range.mp hj; omega)
      have := threshold_past h (le_of_not_gt hn)
      exact he _ (by omega)
    have ha : eta b n = eta a n := by rw [eta,eta,he n le_rfl]
    rw [ha,hv,he n le_rfl]
    have := inverse h (n+1) (eta a n)
    have := gap_two h n
    have := h.inc (show n < n+1 by omega)
    split <;> omega

/-- Entries from zero through n inclusive. -/
def initial (P : Shape) : ℕ → Array ℤ
  | 0 => #[1]
  | n+1 => let b := P.initial n
           b.push (P.next (Form.lookup b) n)

theorem initial_size (P : Shape) (n : ℕ) : (P.initial n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [initial,Array.size_push,ih]

theorem initial_eq (h : P.form.Run a) (n : ℕ) :
    ∀ i ≤ n, Form.lookup (P.initial n) i = a i := by
  induction n with
  | zero =>
    intro i hi
    have h0 := h.init 0 (show 0 < P.form.d from P.width_pos)
    rw [show i = 0 by omega,h0]
    rfl
  | succ n ih =>
    intro i hi
    rw [initial,Form.lookup,Array.getElem?_push,initial_size]
    by_cases he : i = n+1
    · rw [ite_eq_left he,he]
      exact next_eq h ih
    · rw [ite_eq_right he]
      exact ih i (by omega)

end Greedy.AP.Shape

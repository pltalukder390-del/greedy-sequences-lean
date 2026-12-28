module

public import Conjectures.Progressions.Model

/-!
# The inverse relation and discrete Young inequality

eta n counts the holes preceding term n. The threshold for output i is
rank i. Summing eta up to n and rank up to m counts two complementary
parts of a rectangle when m is the inverse threshold at n or n-1.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP

namespace Shape

variable {P : Shape} {a : ℕ → ℤ}

theorem inverse (h : P.form.Run a) (n j : ℕ) :
    j < eta a n ↔ P.rank a j ≤ (n : ℤ) := by
  induction n generalizing j with
  | zero =>
    have h0 := h.init 0 (show 0 < P.form.d from P.width_pos)
    have := eta_eq h 0
    have := rank_lb h j
    omega
  | succ n ih =>
    have h0 := eta_eq h n
    have h1 := eta_eq h (n+1)
    have hg := gap_two h n
    have hm := eta_mono h (show n ≤ n+1 by omega)
    by_cases hj : j < eta a n
    · have := (ih j).mp hj
      omega
    have below : (n : ℤ) < P.rank a j := lt_of_not_ge (mt (ih j).mpr hj)
    constructor
    · intro hnew
      obtain ⟨i,hi⟩ := between h (show a n < a n+1 by omega) (by omega)
      have hr : P.rank a i = a n - (i : ℤ) := by rw [rank,hi]; omega
      have hi' := ih i
      have hije : i = j := by omega
      subst i
      omega
    · intro hnext
      have hj' : j ≤ eta a n := by
        by_contra! bad
        have hl := rank_mono h bad
        have he := ih (eta a n)
        omega
      have hne := h.avoids j (n+1)
      unfold rank at below hnext
      omega

theorem eta_lt (h : P.form.Run a) {k : ℕ} (hk : 0 < k) : eta a k < k := by
  by_contra! hh
  have hr := (inverse h k (k-1)).mp (by omega)
  have hl := rank_lb h (k-1)
  have := P.width_pos
  omega

theorem eta_right (h : P.form.Run a) (k : ℕ) :
    eta a (k+P.s*P.d-1) < k+P.d := by
  have := P.hd
  by_contra! hh
  have hr := (inverse h _ (k+P.d-1)).mp (by exact lt_of_lt_of_le (by omega) hh)
  have hl := rank_lb h (k+P.d-1)
  have := P.width_add
  omega

end Shape

/-- The first n values, omitting the right endpoint. -/
def total (u : ℕ → ℤ) (n : ℕ) := ∑ j ∈ range n, u j

theorem total_add (u : ℕ → ℤ) (k n : ℕ) :
    total u (k+n) - total u k = ∑ j ∈ range n, u (k+j) := by
  rw [total, total, sum_range_add, add_sub_cancel_left]

theorem total_step (u : ℕ → ℤ) (n : ℕ) : total u (n+1) = total u n + u n :=
  sum_range_succ u n

theorem segment_ge {u : ℕ → ℤ} {m n : ℕ} (hm : m ≤ n) {v : ℤ}
    (hu : ∀ i, m ≤ i → i < n → v ≤ u i) :
    ((n : ℤ)-m)*v ≤ total u n - total u m := by
  obtain ⟨r,rfl⟩ : ∃ r, n = m+r := ⟨n-m,by omega⟩
  rw [total_add, Nat.cast_add, add_sub_cancel_left]
  have h : (∑ _j ∈ range r, v) ≤ ∑ j ∈ range r, u (m+j) :=
    sum_le_sum (fun j hj => hu _ (by omega) (by have := mem_range.mp hj; omega))
  simpa using h

theorem segment_le {u : ℕ → ℤ} {m n : ℕ} (hm : m ≤ n) {v : ℤ}
    (hu : ∀ i, m ≤ i → i < n → u i ≤ v) :
    total u n - total u m ≤ ((n : ℤ)-m)*v := by
  obtain ⟨r,rfl⟩ : ∃ r, n = m+r := ⟨n-m,by omega⟩
  rw [total_add, Nat.cast_add, add_sub_cancel_left]
  have h : (∑ j ∈ range r, u (m+j)) ≤ ∑ _j ∈ range r, v :=
    sum_le_sum (fun j hj => hu _ (by omega) (by have := mem_range.mp hj; omega))
  simpa using h

namespace Shape

def area (a : ℕ → ℤ) := total (fun i => (eta a i : ℤ))

variable {P : Shape} {a : ℕ → ℤ}

/-- Equality at the upper inverse threshold. -/
theorem young_eq (h : P.form.Run a) (n : ℕ) :
    area a n + total (P.rank a) (eta a n) = (n : ℤ) * eta a n := by
  induction n with
  | zero =>
    have h0 : eta a 0 = 0 := by
      have := inverse h 0 0
      have := rank_lb h 0
      omega
    simp [area, total, h0]
  | succ n ih =>
    have he : area a (n+1) = area a n + eta a n := total_step _ n
    have hh := eta_mono h (show n ≤ n+1 by omega)
    have mid (j : ℕ) (lo : eta a n ≤ j) (hi : j < eta a (n+1)) :
        P.rank a j = (n : ℤ) + 1 := by
      have := inverse h n j
      have := (inverse h (n+1) j).mp hi
      omega
    have hl := segment_ge hh (fun i lo hi => (mid i lo hi).ge)
    have hu := segment_le hh (fun i lo hi => (mid i lo hi).le)
    rw [Nat.cast_succ]
    linarith

/-- Equality also holds at the lower inverse threshold, which is essential
for strict descent of the index in the upper bound argument. -/
theorem young_prev (h : P.form.Run a) {n : ℕ} (hn : 0 < n) :
    area a n + total (P.rank a) (eta a (n-1)) = (n : ℤ) * eta a (n-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have he : area a (j+1) = area a j + eta a j := total_step _ j
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linarith [young_eq h j]

theorem young (h : P.form.Run a) (n m : ℕ) :
    (n : ℤ) * m ≤ area a n + total (P.rank a) m := by
  have he := young_eq h n
  rcases le_total m (eta a n) with hle | hle
  · have hl := segment_le (u := P.rank a) hle (v := n)
      (fun i _ hi => (inverse h n i).mp hi)
    linarith
  · have hu := segment_ge (u := P.rank a) hle (v := n)
      (fun i hi _ => le_of_not_gt (fun hn => (not_lt.mpr hi) ((inverse h n i).mpr hn.le)))
    linarith

end Shape
end Greedy.AP

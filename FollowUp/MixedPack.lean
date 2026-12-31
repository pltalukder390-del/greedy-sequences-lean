module

public import FollowUp.MixedRoom
public import Mathlib.Data.Finset.Sort

/-!
# Geometric packing of disjoint windows
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

variable {s : Finset ℕ} {X : ℕ → ℤ} {p H U : ℤ} {d m : ℕ}

theorem spread (e : Fin s.card ↪o ℕ) (i r : ℕ) (h : i+r<s.card) :
    e ⟨i,by omega⟩+r ≤ e ⟨i+r,h⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have l : e ⟨i+r,by omega⟩ < e ⟨i+r.succ,h⟩ :=
      e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt l)

/-- In a sorted list, every d-th entry grows geometrically when read
backwards. There can be no more than d*m entries in the given range. -/
theorem packing (hp : 0 < p) (low : ∀ i ∈ s, H ≤ X i)
    (high : ∀ i ∈ s, X i ≤ U)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i+d≤j → (p+1)*X j ≤ p*X i)
    (cap : p^m * U < (p+1)^m * H) : s.card ≤ d*m := by
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have mem (i : Fin s.card) : e i ∈ s := orderEmbOfFin_mem s rfl i
  have walk (l i : ℕ) (h : i+d*l < s.card) :
      (p+1)^l*H ≤ p^l * X (e ⟨i,by omega⟩) := by
    induction l generalizing i with
    | zero => simpa using low _ (mem ⟨i,by simpa using h⟩)
    | succ l ih =>
      rw [Nat.mul_succ] at h
      have tail := ih (i+d) (by omega)
      have pair := sep _ (mem ⟨i,by omega⟩) _ (mem ⟨i+d,by omega⟩) (spread e i d (by omega))
      calc
        _ = (p+1)*((p+1)^l*H) := by ring
        _ ≤ (p+1)*(p^l * X (e ⟨i+d,by omega⟩)) :=
          mul_le_mul_of_nonneg_left tail (by omega)
        _ = p^l*((p+1) * X (e ⟨i+d,by omega⟩)) := by ring
        _ ≤ p^l*(p * X (e ⟨i,by omega⟩)) :=
          mul_le_mul_of_nonneg_left pair (by positivity)
        _ = _ := by ring
  by_contra! no
  exact cap.not_ge ((walk m 0 (by omega)).trans
    (mul_le_mul_of_nonneg_left (high _ (mem ⟨0,by omega⟩)) (by positivity)))

end Greedy.Mixed

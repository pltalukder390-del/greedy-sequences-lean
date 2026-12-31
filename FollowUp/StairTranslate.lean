module

public import FollowUp.StairZone

/-!
# Translating consecutive strings using only membership bits
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Same (a : ℕ → ℕ) (R p q : ℕ) : Prop :=
  ∀ x y, Close R p x → x+q = y+p → (Hit a x ↔ Hit a y)

variable {a b : ℕ → ℕ} {R p q x y i j t k r s : ℕ}

theorem Same.symm (u : Same a R p q) : Same a R q p := by
  intro y x l e
  exact (u x y (by unfold Close at *; omega) e.symm).symm

theorem Same.start (u : Same a R p q) (l : R ≤ q) (c : Close R p (a i)) :
    ∃ j, a i + q = a j + p := by
  have e : a i+q = a i+q-p+p := by unfold Close at c; omega
  obtain ⟨j,g⟩ := (u _ _ c e).mp ⟨i,rfl⟩
  exact ⟨j,by omega⟩

theorem Same.next (u : Same a R p q) (inc : StrictMono a)
    (e : a i+q = a j+p) (l : p ≤ a i+R) (r : a (i+1) ≤ p+R) :
    a (i+1)+q = a (j+1)+p := by
  have h := inc (show i < i+1 by omega)
  have g := inc (show j < j+1 by omega)
  have a1 : a (i+1)+q = a (i+1)+q-p+p := by omega
  obtain ⟨k,c⟩ := (u _ _ ⟨by omega,r⟩ a1).mp ⟨i+1,rfl⟩
  have m := inc.lt_iff_lt.mp (show a j < a k by omega)
  have t := inc.monotone (show j+1 ≤ k by omega)
  by_contra ne
  have b1 : a (j+1)+p-q+q = a (j+1)+p := by omega
  have z := (u _ _ ⟨by omega,by omega⟩ b1).mpr ⟨j+1,rfl⟩
  exact no_term inc (i := i) (by omega) (by omega) z

theorem Same.points (u : Same a R p q) (inc : StrictMono a)
    (e : a i+q = a j+p) (l : p ≤ a i+R) (r : a (i+t) ≤ p+R) :
    a (i+t)+q = a (j+t)+p := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [← Nat.add_assoc] at r
    have lo := inc.monotone (show i ≤ i+t by omega)
    have hi := inc (show i+t < i+t+1 by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc j t]
    exact u.next inc (ih (by omega)) (by omega) r

theorem sum_translate
    (e : ∀ v < s, a (i+shift b r v)+q = a (j+shift b r v)+p) :
    row s b a i r+s*q = row s b a j r+s*p := by
  have h : ∑ v ∈ range s, (a (i+shift b r v)+q) =
      ∑ v ∈ range s, (a (j+shift b r v)+p) :=
    sum_congr rfl fun _ t => e _ (mem_range.mp t)
  simpa [row_sum,sum_add_distrib] using h

end Greedy.Stair

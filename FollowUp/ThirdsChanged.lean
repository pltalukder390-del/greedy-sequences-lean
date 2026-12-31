module

public import FollowUp.ThirdsStart

/-!
# When a consecutive prefix of length max(d,e) changes the history

These counts test the initial segment only. Separate finite-word counts
are carried out by the executable in scan23.c.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several

variable {a : ℕ → ℤ} {d e j k : ℕ}

def changed23 (r : ℕ × ℕ × ℕ) : Bool :=
  let (d,e,j) := r
  decide (min (d+2) (e+j+3) ≤ max d e)

def changed24 (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (d,e,j,k) := r
  decide (min (d+2) (e+j+k+4) ≤ max d e)

theorem change23 (p : (d,e,j) ∈ grid23) (h : Run (marks d []) (marks e [j]) a) :
    (d,e,j) ∈ grid23.filter changed23 ↔ ¬ (∀ i < max d e, a i = (i:ℤ)+1) := by
  obtain ⟨hd,_,he,_,hj⟩ := within23.mp p
  have z : ∀ i ∈ ([] : List ℕ), i ≤ d := by simp
  have l : ∀ i ∈ [j], i ≤ e := by simpa
  rw [prefix_iff h (marked_rule hd z) (marked_rule he l),marked_initial hd z,marked_initial he l]
  simp [List.mem_filter,changed23,p]
  omega

theorem change24 (p : (d,e,j,k) ∈ grid24) (h : Run (marks d []) (marks e [j,k]) a) :
    (d,e,j,k) ∈ grid24.filter changed24 ↔ ¬ (∀ i < max d e, a i = (i:ℤ)+1) := by
  obtain ⟨hd,_,he,_,hj,hk⟩ := within24.mp p
  have z : ∀ i ∈ ([] : List ℕ), i ≤ d := by simp
  have l : ∀ i ∈ [j,k], i ≤ e := by simp [hj.trans hk,hk]
  rw [prefix_iff h (marked_rule hd z) (marked_rule he l),marked_initial hd z,marked_initial he l]
  simp [List.mem_filter,changed24,p]
  omega

set_option maxRecDepth 4000 in
theorem changes :
    (grid23.filter changed23).length = 15 ∧ (grid24.filter changed24).length = 10 ∧
    ((grid23.filter keep23).filter changed23).length = 3 ∧
    ((grid24.filter keep24).filter changed24).length = 4 := by decide

end Greedy.Thirds

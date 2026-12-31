module

public import FollowUp.MirrorGrid
public import FollowUp.MirrorTriple

/-!
# A sharp classification for all even p ≥ 20
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- First integer of the periodic tail, counted from the positive integers. -/
def start (q : ℤ) := loc q (2*q+2) (3*q+2)

variable {q i t : ℤ} {a : ℕ → ℤ}

theorem start_poly (q : ℤ) : start q = 8*q^2+13*q+4 := by
  unfold start loc
  ring

theorem after_start (hq : 10 ≤ q) (ht : 0 ≤ t ∧ t < 4*q+1)
    (hs : start q ≤ loc q i t) : grid q (loc q i t) ↔ tri q (7+q%2) t := by
  have hi : 2*q+2 ≤ i := by
    by_contra! bad
    exact (loc_mono bad hq ht.2 (by omega : 0 ≤ 3*q+2)).not_ge hs
  rw [normalized hq ht]
  unfold tri
  by_cases eq : i = 2*q+2
  · subst i
    unfold start loc at hs
    constructor
    · intro r; cases r <;> omega
    exact fun h => .h rfl (by omega)
  constructor
  · intro r; cases r <;> omega
  exact fun h => .k (by omega) (by omega)

theorem grid_tail (hq : 10 ≤ q) (x : ℤ) (hx : start q ≤ x) :
    grid q x ↔ tri q (7+q%2) (x%(4*q+1)) := by
  have e : loc q (x/(4*q+1)) (x%(4*q+1)) = x := Int.ediv_mul_add_emod x _
  have b := after_start (i := x/(4*q+1)) hq
    ⟨Int.emod_nonneg x (by omega),Int.emod_lt_of_pos x (by omega)⟩ (by rwa [e])
  rwa [e] at b

theorem grid_mismatch (hq : 10 ≤ q) :
    ¬ (grid q (start q-1) ↔ tri q (7+q%2) ((start q-1)%(4*q+1))) := by
  rw [show start q-1 = loc q (2*q+2) (3*q+1) by unfold start loc; ring,
    normalized hq (by omega)]
  have e : loc q (2*q+2) (3*q+1) % (4*q+1) = 3*q+1 := by
    unfold loc
    rw [Int.mul_add_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  rw [e]
  intro bad
  have r := bad.mpr (by unfold tri; omega)
  cases r <;> omega

theorem grid_exact (hq : 10 ≤ q) :
    Exact (grid q) (start q) (4*q+1) (tri q (7+q%2)) :=
  exact_from (by omega) (tri_primitive (by omega)) (grid_tail hq) (grid_mismatch hq)

/-- Exact period, least onset, number of residues and failure of reflection. -/
theorem large_classification (hq : 10 ≤ q)
    (r : Several.Run (back (2*q) (by omega)) (front (2*q) (by omega)) a) :
    Exact (Occurs a) (8*q^2+13*q+4) (4*q+1) (tri q (7+q%2)) ∧
    (triset q (7+q%2)).card = (2*q+2).toNat ∧ ¬ Symmetric (4*q+1) (tri q (7+q%2)) := by
  rw [← start_poly q,tri_symmetric (by omega)]
  exact ⟨(grid_exact hq).congr ((valid_grid hq).characterize r), tri_count (by omega),by omega⟩

end Greedy.Mirror

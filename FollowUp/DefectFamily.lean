module

public import FollowUp.DefectPolynomial
public import FollowUp.SaturationData

/-!
# Supercritical examples whose minimum separations permit a periodic covering
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def first : Form := two 2 1

def second : Form := three 1 0 2

def period (n : ℕ) : ℤ := 3*(n:ℤ)+6

def modSize (n : ℕ) : ℤ := period n*(period n-1)

def special (n : ℕ) : Form := two 1 (3*n+4) (by omega)

def extra (n i : ℕ) : Form := two (i+1) (3*n+4-i+1) (by omega)

def rest (n : ℕ) := (List.range (n+1)).map (extra n)

def family (n : ℕ) := first :: second :: special n :: rest n

variable {n i j : ℕ}

theorem period_le (n : ℕ) : 6 ≤ period n := by unfold period; omega

theorem period_mul (n : ℕ) : period n = 3*((n:ℤ)+2) := by unfold period; ring

theorem mod_pos (n : ℕ) : 0 < modSize n :=
  mul_pos (by have := period_le n; omega) (by have := period_le n; omega)

theorem first_pos : Positive first := two_pos _ _ _ (by decide)

theorem second_pos : Positive second := three_pos _ _ _ _ (by decide)

theorem first_slope : first.slope = 3 := by decide +kernel

theorem second_slope : second.slope = 3 := by decide +kernel

theorem special_pos (n : ℕ) : Positive (special n) := two_pos _ _ _ (by decide)

theorem special_slope (n : ℕ) : (special n).slope = period n-1 := by
  rw [special,two,weights_slope,period]
  omega

theorem extra_pos (n i : ℕ) : Positive (extra n i) := two_pos _ _ _ (by omega)

theorem extra_slope (h : i < n+1) : (extra n i).slope = period n := by
  rw [extra,two,weights_slope,period]
  omega

theorem family_length (n : ℕ) : (family n).length = n+4 := by
  simp [family,rest]

theorem extra_mem (h : i < n+1) : extra n i ∈ rest n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

theorem first_conflict : Clash first second 9 := by
  apply clash_of_common (z := 1) (D := 3)
  · exact ⟨first.d,bridge_all first_pos,by decide +kernel⟩
  · exact ⟨second.d,bridge_all second_pos,by decide +kernel⟩
  all_goals first | decide +kernel | unfold Class; decide +kernel

theorem family_common (n : ℕ) : Common (family n) (modSize n) := by
  intro F f
  have dv : (3:ℤ) ∣ modSize n := by
    refine ⟨((n:ℤ)+2)*(period n-1),?_⟩
    rw [modSize,period_mul]
    ring
  simp only [family,List.mem_cons] at f
  rcases f with rfl|rfl|rfl|m
  · exact ⟨first_pos,by rw [first_slope]; exact dv⟩
  · exact ⟨second_pos,by rw [second_slope]; exact dv⟩
  · exact ⟨special_pos n,by rw [special_slope]; exact dvd_mul_left _ _⟩
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp m
  exact ⟨extra_pos n i,by rw [extra_slope (List.mem_range.mp t)]; exact dvd_mul_right _ _⟩

end Greedy.Defect

module

public import FollowUp.DefectSlots

/-!
# Deleting any rule brings the reciprocal sum strictly below one
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {F : Form} {T : List Form} {n : ℕ}

theorem rest_slope (t : F ∈ rest n) : F.slope = period n := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp t
  exact extra_slope (List.mem_range.mp h)

theorem slow_large (t : F ∈ special n :: rest n) : 3 < F.slope := by
  have u := period_le n
  rcases List.mem_cons.mp t with rfl|v
  · rw [special_slope]; omega
  rw [rest_slope v]
  omega

theorem family_nodup (n : ℕ) : (family n).Nodup := by
  simp only [family,List.nodup_cons]
  refine ⟨?_,?_,?_,List.nodup_range.map (extra_injective n)⟩
  · intro m
    rcases List.mem_cons.mp m with e|e
    · exact first_ne_second e
    have := slow_large e
    rw [first_slope] at this
    omega
  · intro m
    have := slow_large m
    rw [second_slope] at this
    omega
  intro m
  have := rest_slope m
  rw [special_slope] at this
  omega

theorem share_floor (h : F ∈ family n) : period n-1 ≤ (portion (modSize n) F:ℤ) := by
  have r := period_le n
  have k : period n-1 ≤ ((n:ℤ)+2)*(period n-1) := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (n:ℤ)+2 by omega)
      (show 0 ≤ period n-1 by omega)
  simp only [family,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  · rw [first_mass]; exact k
  · rw [second_mass]; exact k
  · rw [special_mass]; omega
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp h
  exact (extra_mass (List.mem_range.mp t)).ge

theorem delete_any (e : (family n).Perm (F::T)) :
    (load (modSize n) T:ℤ) < modSize n := by
  have a := share_floor (e.mem_iff.mpr List.mem_cons_self)
  have b := period_le n
  have t := total_mass n
  have eq : load (modSize n) (family n) = portion (modSize n) F + load (modSize n) T :=
    (e.map (portion (modSize n))).sum_eq
  omega

end Greedy.Defect

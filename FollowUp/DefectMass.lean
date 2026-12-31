module

public import FollowUp.DefectFamily

/-!
# The density excess and an explicit cutoff for the entire family
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {F : Form} {n i : ℕ} {M t : ℤ}

theorem portion_eq (s : 0 < F.slope) (lo : 0 ≤ t) (e : M = F.slope*t) :
    (portion M F : ℤ) = t := by
  rw [portion,Int.ediv_eq_of_eq_mul_right s.ne' e,Int.toNat_of_nonneg lo]

theorem first_mass (n : ℕ) :
    (portion (modSize n) first:ℤ) = ((n:ℤ)+2)*(period n-1) := by
  have s := period_le n
  refine portion_eq (by rw [first_slope]; decide) (mul_nonneg (by omega) (by omega)) ?_
  rw [first_slope,modSize,period_mul]
  ring

theorem second_mass (n : ℕ) :
    (portion (modSize n) second:ℤ) = ((n:ℤ)+2)*(period n-1) := by
  rw [← first_mass,portion,portion,first_slope,second_slope]

theorem special_mass (n : ℕ) : (portion (modSize n) (special n):ℤ) = period n := by
  have := period_le n
  refine portion_eq (by rw [special_slope]; omega) (by omega) ?_
  rw [special_slope,modSize,mul_comm]

theorem extra_mass (h : i < n+1) :
    (portion (modSize n) (extra n i):ℤ) = period n-1 := by
  have := period_le n
  refine portion_eq (by rw [extra_slope h]; omega) (by omega) ?_
  rw [extra_slope h,modSize]

theorem constant_load {L : List Form} (e : ∀ F ∈ L, (portion M F:ℤ) = t) :
    (load M L:ℤ) = L.length*t := by
  induction L with
  | nil => simp [load]
  | cons F L ih =>
    change ((portion M F + load M L:ℕ):ℤ) = _
    rw [Nat.cast_add,e _ List.mem_cons_self,ih (fun G g => e G (List.mem_cons_of_mem F g)),
      List.length_cons,Nat.cast_succ]
    ring

theorem rest_mass (n : ℕ) : (load (modSize n) (rest n):ℤ) = ((n:ℤ)+1)*(period n-1) := by
  have l : (rest n).length = n.succ := by simp [rest]
  rw [← Nat.cast_succ,← l]
  apply constant_load
  intro F h
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  exact extra_mass (List.mem_range.mp m)

theorem total_mass (n : ℕ) : (load (modSize n) (family n):ℤ) = modSize n+1 := by
  change ((portion (modSize n) first+(portion (modSize n) second+
    (portion (modSize n) (special n)+load (modSize n) (rest n))):ℕ):ℤ) = _
  simp only [Nat.cast_add,first_mass,second_mass,special_mass,rest_mass]
  unfold modSize period
  ring

theorem family_cutoff (n : ℕ) (k : ℕ)
    (ok : 3*(modSize n*((n:ℤ)+3)-1) < (modSize n-27)*k) :
    Uniform (family n) ((k:ℤ)*9) := by
  apply first_conflict.bound (mod_pos n) (family_common n) first_slope.le second_slope.le k
  rw [budget_iff]
  change initial (family n) (modSize n) 3 < margin (family n) (modSize n) 3 9*k
  rw [initial,margin,total_mass,family_length,Nat.cast_add]
  norm_num
  linarith only [ok]

theorem small_uniform : Uniform (family 0) 810 := by
  exact family_cutoff 0 90 (by decide +kernel)

theorem growing_uniform (n : ℕ) (p : 0 < n) :
    Uniform (family n) (45*((n:ℤ)+3)) := by
  have l : 9 ≤ period n := by unfold period; omega
  have v : 72 ≤ modSize n :=
    mul_le_mul (show (9:ℤ) ≤ period n from l) (show 8 ≤ period n-1 by omega)
      (by omega) (by omega)
  have big : 0 ≤ ((n:ℤ)+3)*(2*modSize n-135) := mul_nonneg (by omega) (by omega)
  rw [show 45*((n:ℤ)+3) = ((5*(n+3):ℕ):ℤ)*9 by push_cast; ring]
  apply family_cutoff
  push_cast
  linarith only [big]

end Greedy.Defect

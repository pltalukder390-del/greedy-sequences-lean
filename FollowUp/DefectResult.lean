module

public import FollowUp.DefectScale

/-!
# A supercritical family with linearly growing maximum gaps
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def ceilingGap (n : ℕ) : ℤ :=
  if n = 0 then 810 else 45*((n:ℤ)+3)

theorem family_uniform (n : ℕ) : Uniform (family n) (ceilingGap n) := by
  unfold ceilingGap
  split
  · subst n; exact small_uniform
  exact growing_uniform n (by omega)

theorem linear_bounds (n : ℕ) :
    ∃! a, Generates {F | F ∈ family n} a ∧
      (∃ i, (n:ℤ)+2 ≤ a (i+1)-a i) ∧ ∀ i, a (i+1)-a i ≤ ceilingGap n := by
  have r := terms_valid (family_pos n)
  exact ⟨_,⟨r,order_lower r,(family_uniform n).gap (family_pos n) r⟩,
    fun _ t => t.1.unique r⟩

theorem supercritical (n : ℕ) :
    0 < modSize n ∧ Common (family n) (modSize n) ∧
    (family n).Nodup ∧ (family n).length = n+4 ∧
    (load (modSize n) (family n):ℤ) = modSize n+1 ∧
    (∀ F T, (family n).Perm (F::T) → (load (modSize n) T:ℤ) < modSize n) ∧
    scheduled (family n) ∧ Uniform (family n) (ceilingGap n) :=
  ⟨mod_pos n,family_common n,family_nodup n,family_length n,total_mass n,
    fun _ _ h => delete_any h,family_scheduled n,family_uniform n⟩

theorem comparison :
    limit 540540 example43 = 540773 ∧
    (∃! a, Generates {F | F ∈ example43} a ∧ ∀ i, a (i+1)-a i ≤ 1143) :=
  ⟨example43_prior,example43_bound.bounds⟩

end Greedy.Defect

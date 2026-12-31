module

public import FollowUp.DefectWitness0
public import FollowUp.DefectWitness1
public import FollowUp.DefectWitness2

/-!
# Sharpness at the first three parameter values for the greedy sequence
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {n : ℕ} {a : ℕ → ℤ}

def Attained (n : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, StrictMono a ∧ ∃ x, Covered (family n) a x (x+n+6)

theorem actual_upper (r : Generates {F | F ∈ family n} a) (i : ℕ) :
    a (i+1)-a i ≤ (n:ℤ)+7 := (exact_width_upper n).gap (family_pos n) r i

theorem greedy_first_three (small : n ≤ 2) (r : Generates {F | F ∈ family n} a) :
    IsGreatest (Set.range (fun i => a (i+1)-a i)) ((n:ℤ)+7) := by
  constructor
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with e|e|e
    · subst n
      obtain ⟨u,v⟩ := endpoints0 r
      exact ⟨751,by change a 752-a 751=_; omega⟩
    · subst n
      obtain ⟨u,v⟩ := endpoints1 r
      exact ⟨1495,by change a 1496-a 1495=_; omega⟩
    subst n
    obtain ⟨u,v⟩ := endpoints2 r
    exact ⟨7571,by change a 7572-a 7571=_; omega⟩
  rintro _ ⟨i,rfl⟩
  exact actual_upper r i

theorem attained_small (small : n ≤ 2) : Attained n := by
  have r := terms_valid (family_pos n)
  obtain ⟨i,g⟩ := (greedy_first_three small r).1
  change terms (family n) (i+1) - terms (family n) i = (n:ℤ)+7 at g
  exact ⟨_,r.inc,_,(covered_gap (family_pos n) r i).sub le_rfl (by omega)⟩

theorem greedy_bounds (n : ℕ) :
    ∃! a, Generates {F | F ∈ family n} a ∧
      (∃ i, (n:ℤ)+2 ≤ a (i+1)-a i) ∧ ∀ i, a (i+1)-a i ≤ (n:ℤ)+7 := by
  have r := terms_valid (family_pos n)
  exact ⟨_,⟨r,order_lower r,actual_upper r⟩,fun _ s => s.1.unique r⟩

end Greedy.Defect

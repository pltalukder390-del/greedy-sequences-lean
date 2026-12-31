module

public import FollowUp.SaturationCases

/-!
# A uniform bound of nine for the nineteen archived critical samples
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

variable {L : List Form} {M N : ℤ}

def cases19 : List (ℕ × List Form) :=
  [(6,case6), (9,case9), (12,case12), (17,case17),
   (20,case20), (42,case42), (45,case45), (48,case48),
   (53,case53), (590,case590), (642,case642), (691,case691),
   (748,case748), (751,case751), (801,case801), (831,case831),
   (843,case843), (844,case844), (867,case867)]

theorem nineteen : cases19.length = 19 ∧ (cases19.map Prod.fst).Nodup := by decide

theorem Verified.nine (v : Verified L M N) (le : N ≤ 9) :
    ∃ m : ℤ, Verified L m 9 := by
  refine ⟨M,v.1,?_⟩
  intro a inc x y w
  exact (v.2 a inc _ _ w).trans_le le

theorem all_verified : ∀ e ∈ cases19, ∃ M : ℤ, Verified e.2 M 9 := by
  simp only [cases19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨verified6.nine (by decide),verified9.nine (by decide),
    verified12.nine (by decide),verified17.nine (by decide),
    verified20.nine (by decide),verified42.nine (by decide),
    verified45.nine (by decide),verified48.nine (by decide),
    verified53.nine (by decide),verified590.nine (by decide),
    verified642.nine (by decide),verified691.nine (by decide),
    verified748.nine (by decide),verified751.nine (by decide),
    verified801.nine (by decide),verified831.nine (by decide),
    verified843.nine (by decide),verified844.nine (by decide),
    verified867.nine (by decide)⟩

theorem all_nineteen (e : ℕ × List Form) (m : e ∈ cases19) :
    ∃! a, Generates {F | F ∈ e.2} a ∧ ∀ i, a (i+1)-a i ≤ 9 := by
  obtain ⟨_,v⟩ := all_verified e m
  exact v.bounds

theorem row691 : (691,case691) ∈ cases19 := by
  unfold cases19
  repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

end Greedy.Saturation

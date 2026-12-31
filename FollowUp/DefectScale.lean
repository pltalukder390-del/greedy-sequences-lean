module

public import FollowUp.DefectLower

/-!
# A comparison with the bound from a common multiple
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def group (m : ℕ) : List Form :=
  (List.range m).map (fun i => two (i+1) (18*m-2-i+1) (by omega))

def example43 := first :: second ::
  (group 2 ++ group 3 ++ group 5 ++ group 7 ++ group 11 ++ group 13)

theorem group_common {m : ℕ} (d : (18:ℤ)*m ∣ 540540) : Common (group m) 540540 := by
  intro F f
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp f
  have := List.mem_range.mp h
  refine ⟨two_pos _ _ _ (by omega),?_⟩
  rw [two,weights_slope]
  convert d using 1
  omega

theorem join_common {L T : List Form} {M : ℤ} (a : Common L M) (b : Common T M) :
    Common (L++T) M := by
  intro F f
  rcases List.mem_append.mp f with f|f
  · exact a F f
  exact b F f

theorem example43_critical : Critical example43 540540 := by
  refine ⟨by decide,?_,by decide +kernel⟩
  unfold example43 Common
  rw [List.forall_mem_cons,List.forall_mem_cons]
  refine ⟨⟨first_pos,by decide +kernel⟩,⟨second_pos,by decide +kernel⟩,?_⟩
  repeat' first | apply join_common | exact group_common (by decide +kernel)

theorem example43_length : example43.length = 43 := by decide +kernel

theorem example43_prior : limit 540540 example43 = 540773 := by decide +kernel

theorem example43_bound : Verified example43 540540 1143 := by
  refine ⟨example43_critical,?_⟩
  have b := first_conflict.critical example43_critical first_slope.le second_slope.le
  change Uniform example43 ((3*((example43.length:ℤ)-1)+1)*9) at b
  rw [example43_length] at b
  norm_num at b
  exact b

end Greedy.Defect

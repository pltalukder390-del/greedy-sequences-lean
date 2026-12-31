module

public import FollowUp.NineObstruction
public import FollowUp.NineSizes

/-!
# None of the nine membership words or gap sequences is ultimately periodic
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

theorem aperiodic1 : Aperiodic rule1 :=
  Example1.quotient_valid.obstruction Example1.valid ⟨92,4,537,3,21⟩ (by decide +kernel)

theorem aperiodic2 : Aperiodic rule2 :=
  Example2.quotient_valid.obstruction Example2.valid ⟨26,5,142,3,25⟩ (by decide +kernel)

theorem aperiodic3 : Aperiodic rule3 :=
  Example3.quotient_valid.obstruction Example3.valid ⟨19,1,168,2,4⟩ (by decide +kernel)

theorem aperiodic4 : Aperiodic rule4 :=
  Example4.quotient_valid.obstruction Example4.valid ⟨616,6,1892,5,98⟩ (by decide +kernel)

theorem aperiodic5 : Aperiodic rule5 :=
  Example5.quotient_valid.obstruction Example5.valid ⟨151,7,1202,4,53⟩ (by decide +kernel)

theorem aperiodic6 : Aperiodic rule6 :=
  Example6.quotient_valid.obstruction Example6.valid ⟨31,4,1642,5,215⟩ (by decide +kernel)

theorem aperiodic7 : Aperiodic rule7 :=
  Example7.quotient_valid.obstruction Example7.valid ⟨815,3,1743,6,180⟩ (by decide +kernel)

theorem aperiodic8 : Aperiodic rule8 :=
  Example8.quotient_valid.obstruction Example8.valid ⟨63,5,302,5,38⟩ (by decide +kernel)

theorem aperiodic9 : Aperiodic rule9 :=
  Example9.quotient_valid.obstruction Example9.valid ⟨1372,6,6762,6,153⟩ (by decide +kernel)

/-- Neither membership nor the gap sequence is ultimately periodic, in any row. -/
theorem aperiodic : ∀ p ∈ rules, Aperiodic p := by
  intro p h
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact aperiodic1
  · exact aperiodic2
  · exact aperiodic3
  · exact aperiodic4
  · exact aperiodic5
  · exact aperiodic6
  · exact aperiodic7
  · exact aperiodic8
  · exact aperiodic9

end Greedy.Ternary

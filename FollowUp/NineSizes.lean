module

public import FollowUp.NineTheorem
public import FollowUp.NineData.S1
public import FollowUp.NineData.S2
public import FollowUp.NineData.S3
public import FollowUp.NineData.S4
public import FollowUp.NineData.S5
public import FollowUp.NineData.S6
public import FollowUp.NineData.S7
public import FollowUp.NineData.S8
public import FollowUp.NineData.S9

/-!
# Exact state complexity for every row of Conjecture 7.10
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

def sizes : List ℕ := [485,1414,147,782,518,510,1948,2445,1515]

/-- Minimal deterministic membership automata. They must recognize every
ternary word, most significant digit first, including the empty word. -/
theorem exact_sizes : ∀ e ∈ rules.zip sizes, ∀ a, Run e.1.first e.1.second a →
    Lag.Minimal a 3 e.2 := by
  intro e h
  simp only [rules,sizes,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Example1.minimal
  · exact Example2.minimal
  · exact Example3.minimal
  · exact Example4.minimal
  · exact Example5.minimal
  · exact Example6.minimal
  · exact Example7.minimal
  · exact Example8.minimal
  exact Example9.minimal

/-- Joint summary, with existence included. -/
theorem complete : ∀ e ∈ rules.zip sizes, Conjecture e.1 ∧
    ∀ a, Run e.1.first e.1.second a → Lag.Minimal a 3 e.2 := by
  rintro ⟨p,k⟩ t
  exact ⟨conjecture_7_10 p (List.of_mem_zip t).1,exact_sizes _ t⟩

end Greedy.Ternary

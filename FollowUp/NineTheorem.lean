module

public import FollowUp.NineData.T1
public import FollowUp.NineData.T2
public import FollowUp.NineData.T3
public import FollowUp.NineData.T4
public import FollowUp.NineData.T5
public import FollowUp.NineData.T6
public import FollowUp.NineData.T7
public import FollowUp.NineData.T8
public import FollowUp.NineData.T9

/-!
# All nine rows of Thanh's Conjecture 7.10
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- Coefficients in time order, including the candidate coefficient. -/
def vector (F : Form) := (List.range F.d).map F.c ++ [F.last]

def row (p : Spec) := (vector p.first,vector p.second,p.G)

/-- Printed in exactly the order of the question. -/
theorem parameters : rules.map row =
    [([1,2],[-2,3],6),([2,1],[4,-3],17),([2,1],[3,-4,2],5),
     ([2,1],[-1,1,1],5),([1,2],[2,-4,3],6),([2,1],[2,-4,3],6),
     ([2,1],[1,2,-2],11),([2,1],[2,0,-1],8),([1,1,1],[3,-2],8)] := by
  decide +kernel

/-- Existence, uniqueness, ternary automaticity and the attained sharp gap for
each of the nine pairs, including the five without observed window closure. -/
theorem conjecture_7_10 : ∀ p ∈ rules, Conjecture p := by
  intro p t
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Example1.resolved
  · exact Example2.resolved
  · exact Example3.resolved
  · exact Example4.resolved
  · exact Example5.resolved
  · exact Example6.resolved
  · exact Example7.resolved
  · exact Example8.resolved
  exact Example9.resolved

end Greedy.Ternary

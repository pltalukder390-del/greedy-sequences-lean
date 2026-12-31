module

public import FollowUp.NineMachine

/-!
# Soundness of the ternary state and adjacency tests
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Machine.Valid
variable {p : Spec} {M : Machine} {i j n : ℕ}

theorem siblings (v : M.Valid p) (n : ℕ) (w : j<2) :
    M.Adj (M.state (3*n+j)) (M.state (3*n+j+1)) := by
  have l := v.inside n
  rw [v.read _ (by omega : j<3),add_assoc,v.read _ (by omega : j+1<3)]
  refine ⟨M.inner (M.state n) j,?_⟩
  obtain ⟨a,b⟩ := (v.vertices _ l).2.2.2.2.2
  interval_cases j
  · exact a
  exact b

theorem bridge (v : M.Valid p) (w : M.Adj (M.state n) (M.state (n+1))) :
    M.Adj (M.state (3*n+2)) (M.state (3*n+2+1)) := by
  obtain ⟨e,l,t,u⟩ := w
  have c := (v.edges e l).2.2.2
  rw [t,u] at c
  rw [show 3*n+2+1=3*(n+1)+0 by omega,v.read n (by decide : 2<3),
    v.read (n+1) (by decide : 0<3)]
  exact ⟨_,c⟩

theorem adjacency (v : M.Valid p) (n : ℕ) :
    M.Adj (M.state n) (M.state (n+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases d : n%3<2
    · have t := v.siblings (n/3) d
      rwa [Nat.div_add_mod] at t
    have t := v.bridge (ih (n/3) (by omega))
    rwa [show 3*(n/3)+2=n by omega] at t

theorem trace (v : M.Valid p) : Trace p M.stream where
  start := by
    unfold stream
    rw [M.state_zero]
    exact v.root.choose_spec.2.2.1
  ok n := (v.vertices _ (v.inside n)).1
  link n := by
    obtain ⟨e,l,t,u⟩ := v.adjacency n
    have c := (v.edges e l).2.2.1
    rw [t,u] at c
    exact c

theorem predictions (v : M.Valid p) : Predictions p M.stream := by
    intro n j w
    unfold stream
    rw [v.read n w]
    exact (v.branch_at (v.inside n) w).2

theorem automatic (v : M.Valid p) :
    Automatic 3 (fun n => Occurs (listOf M.stream) n) := by
  let key (n : ℕ) : Fin M.size := ⟨M.state n,v.inside n⟩
  apply automatic_of_key (by decide) key
  · intro a b eq
    have t : M.state a=M.state b := congrArg Fin.val eq
    rw [← v.trace.bit,← v.trace.bit]
    unfold stream
    rw [t]
  intro a b eq r
  have t : M.state a=M.state b := congrArg Fin.val eq
  apply Fin.ext
  change M.state _=M.state _
  rw [v.read _ r.isLt,v.read _ r.isLt,t]

theorem resolves (v : M.Valid p) : Conjecture p := by
  apply v.trace.resolve v.predictions v.automatic
  obtain ⟨i,_,_,_,l,t,u⟩ := v.root
  obtain ⟨n,e⟩ := v.reaches l
  exact ⟨n,by unfold stream; rw [e,t],by unfold stream; rw [e,u]⟩

end Machine.Valid

end Greedy.Ternary

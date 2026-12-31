module

public import FollowUp.WideTable

/-!
# Adjacency and the binary greedy law at every positive integer
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Table
variable (D : Table)

/-- State reached by the canonical binary expansion. -/
def state (n : ℕ) : ℕ :=
  if h : n=0 then 0 else D.step (state (n/2)) (n%2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def stream (n : ℕ) := (D.label (D.state n)).cell
def Adj (x y : ℕ) := ∃ e, D.names e x y

theorem zero : D.state 0=0 := by rw [state,dite_eq_left rfl]

namespace Valid
variable {D : Table} {i j n : ℕ}

theorem read (v : D.Valid) (n : ℕ) (w : j<2) :
    D.state (2*n+j)=D.step (D.state n) j := by
  rw [state]
  split
  next =>
    rw [show n=0 by omega,show j=0 by omega,D.zero,v.start.2.1]
  next =>
    rw [show (2*n+j)/2=n by omega,show (2*n+j)%2=j by omega]

theorem branch (v : D.Valid) (u : i<D.m) (w : j<2) : D.moves i j := by
  obtain ⟨_,a,b,_⟩ := v.rows i u
  interval_cases j <;> assumption

theorem inside (v : D.Valid) (n : ℕ) : D.state n<D.m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|l
    · rw [D.zero]; exact v.start.1
    have z := Nat.mod_lt n (by decide : 0<2)
    have e := v.read (n/2) z
    rw [Nat.div_add_mod] at e
    rw [e]
    exact (v.branch (ih _ (by omega)) z).1

theorem even (v : D.Valid) (k : ℕ) : D.Adj (D.state (2*k)) (D.state (2*k+1)) := by
  have e := v.read k (by decide : 0<2)
  rw [add_zero] at e
  rw [e,v.read k (by decide : 1<2)]
  exact ⟨_,(v.rows _ (v.inside k)).2.2.2⟩

theorem odd (v : D.Valid) (h : D.Adj (D.state n) (D.state (n+1))) :
    D.Adj (D.state (2*n+1)) (D.state (2*n+1+1)) := by
  obtain ⟨e,l,t,u⟩ := h
  have c := (v.edges e l).2.2.2
  rw [t,u] at c
  rw [show 2*n+1+1=2*(n+1)+0 by omega,v.read n (by decide : 1<2),
    v.read (n+1) (by decide : 0<2)]
  exact ⟨_,c⟩

theorem adjacency (v : D.Valid) (n : ℕ) :
    D.Adj (D.state n) (D.state (n+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases l : n%2=0
    · have t := v.even (n/2)
      rwa [show 2*(n/2)=n by omega] at t
    have t := v.odd (ih (n/2) (by omega))
    rwa [show 2*(n/2)+1=n by omega] at t

theorem trace (v : D.Valid) : Trace cfg D.stream where
  start := by
    unfold stream
    rw [D.zero]
    exact Label.start _ v.start.2.2
  ok n := Label.bounds _ (v.rows _ (v.inside n)).1
  link n := by
    obtain ⟨e,l,t,u⟩ := v.adjacency n
    have g := (v.edges e l).2.2.1
    rw [t,u] at g
    exact Label.agrees _ _ g

theorem law (v : D.Valid) : Proof.BinaryLaw D.stream := by
  intro n j w l
  have g := (v.branch (v.inside n) w).2
  rw [←v.read n w] at g
  rcases g with ⟨t,a,rfl⟩|b
  · have z := v.trace.never_zero n t a
    omega
  unfold stream
  rw [Label.allowed]
  exact b

theorem run (v : D.Valid) : Run plus backward (listOf D.stream) :=
  Proof.run v.trace v.law

theorem unique (v : D.Valid) : Solves := ⟨_,v.run,fun _ h => h.unique v.run⟩

theorem automatic (v : D.Valid) :
    Automatic 2 (fun n => Occurs (listOf D.stream) n) := by
  let key (n : ℕ) : Fin D.m := ⟨D.state n,v.inside n⟩
  apply automatic_of_key (by decide) key
  · intro a b e
    have t : D.state a=D.state b := congrArg Fin.val e
    rw [←v.trace.bit,←v.trace.bit]
    unfold stream
    rw [t]
  intro a b e r
  have t : D.state a=D.state b := congrArg Fin.val e
  apply Fin.ext
  change D.state _=D.state _
  rw [v.read _ r.isLt,v.read _ r.isLt,t]

end Valid
end Table

end Greedy.DyadicPair

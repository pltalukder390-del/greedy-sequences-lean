module

public import FollowUp.UpperGapRules
public import FollowUp.UpperTrailRules
public import FollowUp.UpperCountRules
public import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Checking an arbitrary selection of local constraints against a single interpretation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

open Std.Sat Std.Tactic.BVDecide

inductive Rule where
  | pair (p : PairRule)
  | block (p : BlockRule)
  | count (p : CountRule)

def Rule.line (c : Test) : Rule → Line
  | .pair p => p.line
  | .block p => p.line
  | .count p => p.line c

theorem Rule.valid {A : Finset ℕ} {c : Test} {u : ℕ} (bad : Failure A c u) (p : Rule) :
    Holds (meaning A c u) (p.line c) := by
  cases p with
  | pair q => exact q.valid bad.free
  | block q => exact q.valid bad.free
  | count q => exact q.valid bad

structure Entry where
  rule : Rule
  clause : List (ℕ × Bool)

structure Recipe where
  labels : Array Label
  entries : Array Entry

def Recipe.label (d : Recipe) (n : ℕ) : Label := d.labels[n]?.getD (.mem 0 0)

def Recipe.decode (d : Recipe) (e : Entry) : Line :=
  e.clause.map fun x => (d.label x.1,x.2)

def Recipe.matchesRule (d : Recipe) (c : Test) (e : Entry) : Bool :=
  decide (d.decode e = e.rule.line c)

def Recipe.consistent (d : Recipe) (c : Test) : Bool := d.entries.all (d.matchesRule c)

def Recipe.formula (d : Recipe) : CNF ℕ :=
  ⟨d.entries.map fun e => CNF.Clause.ofLiterals e.clause⟩

def Recipe.accepts (d : Recipe) (c : Test) (p : Array LRAT.IntAction) : Bool :=
  d.consistent c && LRAT.check p d.formula

variable {A : Finset ℕ} {c : Test} {u : ℕ}

theorem Recipe.clause_sat (d : Recipe) (bad : Failure A c u) (e : Entry)
    (m : d.matchesRule c e) (a : ℕ → Bool)
    (h : ∀ n, a n = true ↔ meaning A c u (d.label n)) :
    (CNF.Clause.ofLiterals e.clause).eval a := by
  have b := e.rule.valid bad
  rw [matchesRule,decide_eq_true_eq] at m
  rw [← m,decode,Holds] at b
  obtain ⟨l,mem,sat⟩ := b
  obtain ⟨⟨i,v⟩,hi,rfl⟩ := List.mem_map.mp mem
  rw [← CNF.Clause.sat_def,CNF.Clause.sat_iff_exists_mem_eq]
  refine ⟨(i,v),?_,?_⟩
  · change (i,v) ∈ (CNF.Clause.ofLiterals e.clause).literals
    rwa [CNF.Clause.literals_ofLiterals]
  change a i = v
  rw [Bool.eq_iff_iff,h]
  exact sat

theorem Recipe.excludes (d : Recipe) (ok : d.consistent c) (unsat : d.formula.Unsat) :
    Local c := by
  classical
  apply local_of_exclusion
  intro A u bad
  let a := fun i => decide (meaning A c u (d.label i))
  have h : ∀ i, a i = true ↔ meaning A c u (d.label i) :=
    fun _ => decide_eq_true_eq.to_iff
  have y : d.formula.eval a = true := by
    rw [CNF.eval,formula,Array.all_eq_true_iff_forall_mem]
    intro v hv
    obtain ⟨e,mem,rfl⟩ := Array.mem_map.mp hv
    exact d.clause_sat bad e (Array.all_eq_true_iff_forall_mem.mp ok e mem) a h
  rw [unsat a] at y
  contradiction

/-- Neither the provenance of the clauses nor the output of a SAT solver needs to be trusted. -/
theorem Recipe.sound {d : Recipe} {p : Array LRAT.IntAction} (check : d.accepts c p) :
    Local c := by
  rw [accepts,Bool.and_eq_true] at check
  exact d.excludes check.1 (LRAT.check_sound _ _ check.2)

end Greedy.Upper

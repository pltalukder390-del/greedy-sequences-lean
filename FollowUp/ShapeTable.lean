module

public import FollowUp.ShapeRoster

/-!
# A parameter-free table for deduplicating the records
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

def entry (d a : ℤ) (P M Q N : Bool) (g : ℤ) : Code :=
  ⟨false,decide (g=a),decide (P=true ∧ g<d),decide (g=d+1),
    decide (M=true ∧ 1≤g ∧ g≤d),decide (Q=true ∧ g=0),decide (N=true ∧ 2≤g)⟩

def table (d a : ℤ) (P M Q N Z : Bool) : Finset Code :=
  let c : Code := ⟨false,false,false,true,false,Q,false⟩
  let e : Code := ⟨false,false,false,false,false,Q,false⟩
  let g := entry d a P M Q N
  {if Z then merged else origin,c,if 2≤a then blank else c,if 1≤a then e else c,
   g 0,g 1,g a,g (if a=1 then d-1 else 1),g d,g (d+if Q then 1 else 0)}

def count (d a : ℤ) (P M Q N Z : Bool) : ℕ :=
  if Q then
    if P then 9 else if a=1 then 6 else if N then 8 else 7
  else if !P then if a=0 then 4 else 5
  else if !M then if d=1 then 4 else 5
  else if a=0 then (if d=1 then 4 else 5) - (if Z then 1 else 0)
  else if d=2 then 6 else 7

def legal (d a : ℤ) (P M Q N Z : Bool) : Bool :=
  decide (a<d ∧ (P=true ∨ M=true) ∧ (Q=true → 1≤a ∧ M=true ∧ (P=true → 2≤a)) ∧
    (N=true → Q=true ∧ P=false ∧ 3≤d) ∧ (Z=true → a=0 ∧ P=true ∧ M=true))

def valid (d a : ℤ) (P M Q N Z : Bool) : Bool :=
  !legal d a P M Q N Z ||
    let k := count d a P M Q N Z
    decide ((table d a P M Q N Z).card=k ∧ 3≤k ∧ k≤9)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem table_checked : ∀ (d : Fin 4) (a : Fin 3) (P M Q N Z : Bool),
    valid d.val a.val P M Q N Z=true := by decide +kernel

end Greedy.Lag.Below

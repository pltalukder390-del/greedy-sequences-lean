module

public import FollowUp.UpperLogic

/-!
# Sparse blocks of consecutive members as finite implications
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

inductive BlockRule where
  | skip (r j k v : ℕ)
  | extend (r j k v : ℕ)
  | useSum (r j k v : ℕ)
deriving Repr

def stepPremises (r j k v : ℕ) : Line :=
  requireTrail r j k v ++ [(.mem r (j+1),false)]

def BlockRule.line : BlockRule → Line
  | .skip r j k v =>
      [(.trail r j k v,false),(.mem r (j+1),true),(.trail r (j+1) k v,true)]
  | .extend r j k v =>
      stepPremises r j k v ++ [(.trail r (j+1) (k+1) (v+(j+1)),true)]
  | .useSum r j k v =>
      if tested (k+1) then
        stepPremises r j k v ++
          [if k+1 = 2 then (.force ((k+1)*r) (v+(j+1)),true)
           else (.mem ((k+1)*r) (v+(j+1)),false)]
      else fallback

variable {A : Finset ℕ} {c : Test} {u : ℕ}

theorem stepPremises_spec {r j k v : ℕ} (h : ¬ Holds (meaning A c u) (stepPremises r j k v)) :
    Trail A (r*u+(j+1)) (k+1) ((k+1)*(r*u)+(v+(j+1))) := by
  rw [stepPremises,holds_append,not_or] at h
  have m : r*u+(j+1) ∈ A := by simpa [meaning] using h.2
  rw [← Nat.add_assoc] at m
  have q := (requireTrail_spec h.1).take m
  rw [← Nat.add_assoc (r*u) j,
    show (k+1)*(r*u)+(v+(j+1)) = k*(r*u)+v+(r*u+j+1) by ring]
  exact q

theorem BlockRule.valid (f : Free A) (p : BlockRule) : Holds (meaning A c u) p.line := by
  cases p with
  | skip r j k v =>
    simp only [line,holds_neg,holds_pos,holds_nil,or_false,meaning]
    rw [← Nat.add_assoc]
    exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun a =>
      (not_not.mp h).skip a
  | extend r j k v =>
    rw [line,holds_append]
    exact or_iff_not_imp_left.mpr fun h => holds_pos.mpr (.inl (stepPremises_spec h))
  | useSum r j k v =>
    rw [line]
    split
    · next b =>
      rw [holds_append]
      apply or_iff_not_imp_left.mpr
      intro h
      have q := stepPremises_spec h
      split
      · next e =>
        rw [e] at q
        apply holds_pos.mpr
        left
        rw [meaning,Nat.mul_assoc,e]
        exact q.force
      · apply holds_neg.mpr
        left
        rw [meaning,Nat.mul_assoc]
        exact q.ban f b
    · exact holds_fallback _

end Greedy.Upper

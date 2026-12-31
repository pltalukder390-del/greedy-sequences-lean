module

public import FollowUp.NineLoops

/-!
# An executable nonperiodicity test using six small indices
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

def Aperiodic (p : Spec) := ∀ a, Run p.first p.second a →
  ¬Trap.Eventual (fun n => Occurs a n) ∧ ¬PeriodicGaps a

structure Witness where
  a : ℕ
  d : ℕ
  x : ℕ
  b : ℕ
  r : ℕ

namespace Small
variable (S : Small) (C : Packed)

def locate : ℕ → ℕ → ℕ
  | 0, _ => C.project 0
  | k+1, n => S.step (locate k (n/3)) (n%3)

def tests (w : Witness) : Prop :=
  let k := S.locate C 16
  1<3^w.b ∧ 0<w.a ∧ w.a≤w.x ∧ w.r<3^w.b ∧
  3^w.b*(w.x+w.d)+w.r<3^16 ∧
  k w.a=k (w.a+w.d) ∧ k (3^w.b*w.x+w.r)=k w.x ∧
  k (3^w.b*(w.x+w.d)+w.r)=k (w.x+w.d) ∧ S.out (k w.x)≠S.out (k (w.x+w.d))
instance (w : Witness) : Decidable (S.tests C w) := by unfold tests; infer_instance

namespace Valid
variable {S : Small} {C : Packed} {p : Spec}

theorem evaluates (v : S.Valid C) (h : C.machine.Valid p) {n k : ℕ} (l : n<3^k) :
    S.locate C k n=key C n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at l
    rw [show n=0 by omega,locate,key,Machine.state_zero]
  | succ k ih =>
    rw [pow_succ'] at l
    have z := v.move h (n/3) (Nat.mod_lt n (by decide : 0<3))
    rw [Nat.div_add_mod] at z
    rw [locate,ih (by omega),z]

theorem obstruction (v : S.Valid C) (h : C.machine.Valid p) (w : Witness)
    (test : S.tests C w) : Aperiodic p := by
  intro a s
  rw [s.unique (h.trace.run h.predictions)]
  obtain ⟨b,l,le,r,g,e,u,z,t⟩ := test
  have m := Nat.mul_le_mul_left (3^w.b) (Nat.le_add_right w.x w.d)
  have f := Nat.le_mul_of_pos_left (w.x+w.d) (show 0<3^w.b by omega)
  have atKey {n : ℕ} (l : n≤3^w.b*(w.x+w.d)+w.r) :
      S.locate C 16 n=key C n := v.evaluates h (by omega)
  rw [atKey (by omega),atKey (by omega)] at e
  rw [atKey (by omega),atKey (by omega)] at u
  rw [atKey le_rfl,atKey (by omega)] at z
  rw [atKey (by omega),atKey (by omega)] at t
  have out := (v.residues h).take
  have main : ¬Trap.Eventual (fun n => Occurs (listOf C.machine.stream) n) := by
    refine Loops.obstruction (K:=key C) ?_ ?_ b l le r e u z ?_
    · intro i j q d c
      rw [v.move h _ c,v.move h _ c,q]
    · intro i j q
      rw [←out,←out,Function.comp_apply,Function.comp_apply,q]
    intro eq
    rw [←out,←out] at eq
    exact t (Bool.eq_iff_iff.mpr eq)
  exact ⟨main,Loops.not_gaps (h.trace.run h.predictions).inc main⟩

end Valid
end Small

end Greedy.Ternary

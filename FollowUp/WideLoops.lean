module

public import FollowUp.WideLower
public import FollowUp.NineLoops

/-!
# A binary loop that rules out every eventual period
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Blocks
open Ternary.Loops
variable {K : ℕ → ℕ}

/-- Equality of keys propagates from single digits to an arbitrary fixed
number of binary digits, with all leading zeros permitted. -/
theorem block (next : ∀ i j, K i=K j → ∀ z<2, K (2*i+z)=K (2*j+z)) (b : ℕ)
    (i j : ℕ) (e : K i=K j) (z : ℕ) (l : z<2^b) :
    K (2^b*i+z)=K (2^b*j+z) := by
  induction b generalizing z with
  | zero =>
    rw [pow_zero] at l
    simpa [show z=0 by omega] using e
  | succ b ih =>
    rw [pow_succ'] at l ⊢
    have m := next _ _ (ih (z/2) (by omega)) (z%2) (by omega)
    simp only [mul_add,add_assoc,Nat.div_add_mod,←mul_assoc] at m
    exact m

theorem obstruction {A : ℕ → Prop} {K : ℕ → ℕ} {d b a x r : ℕ}
    (next : ∀ i j, K i=K j → ∀ z<2, K (2*i+z)=K (2*j+z))
    (out : ∀ i j, K i=K j → (A i ↔ A j))
    (two : 1<2^b) (l : 0<a) (le : a≤x) (s : r<2^b)
    (eq : K a=K (a+d)) (f : K (2^b*x+r)=K x)
    (g : K (2^b*(x+d)+r)=K (x+d)) (bad : ¬(A x ↔ A (x+d))) :
    ¬ Trap.Eventual A := by
  rintro ⟨t,p,w,h⟩
  obtain ⟨u,v,D,L,m,n,e,c,y,z⟩ := magnify two l le s (block next b) eq f g (t+p)
  have o := copy (d:=D) h (by omega : t≤u) e w (fun i k => out _ _ (c i (by omega)))
  exact bad ((out _ _ y).symm.trans (o.trans (out _ _ z)))

end Blocks

def NoPeriod := ∀ a, Run plus backward a →
  ¬Trap.Eventual (fun n => Occurs a n) ∧ ¬PeriodicGaps a

structure Loop where
  a : ℕ
  d : ℕ
  x : ℕ
  b : ℕ
  r : ℕ

namespace Compact
variable (S : Compact) (C : Pages)

def locate : ℕ → ℕ → ℕ
  | 0, _ => C.project 0
  | k+1, n => S.step (locate k (n/2)) (n%2)

def tests (w : Loop) : Prop :=
  let k := S.locate C 17
  1<2^w.b ∧ 0<w.a ∧ w.a≤w.x ∧ w.r<2^w.b ∧
  2^w.b*(w.x+w.d)+w.r<2^17 ∧
  k w.a=k (w.a+w.d) ∧ k (2^w.b*w.x+w.r)=k w.x ∧
  k (2^w.b*(w.x+w.d)+w.r)=k (w.x+w.d) ∧ S.out (k w.x)≠S.out (k (w.x+w.d))
instance (w : Loop) : Decidable (S.tests C w) := by unfold tests; infer_instance

namespace Valid
variable {S : Compact} {C : Pages}

theorem evaluates (v : S.Valid C) (h : C.table.Valid) {n k : ℕ} (l : n<2^k) :
    S.locate C k n=key C n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at l
    rw [show n=0 by omega,locate,key,Table.zero]
  | succ k ih =>
    rw [pow_succ'] at l
    have z := v.move h (n/2) (Nat.mod_lt n (by decide : 0<2))
    rw [Nat.div_add_mod] at z
    rw [locate,ih (by omega),z]

theorem obstruction (v : S.Valid C) (h : C.table.Valid) (w : Loop)
    (test : S.tests C w) : NoPeriod := by
  intro a s
  rw [s.unique (h.run)]
  obtain ⟨b,l,le,r,g,e,u,z,t⟩ := test
  have m := Nat.mul_le_mul_left (2^w.b) (Nat.le_add_right w.x w.d)
  have f := Nat.le_mul_of_pos_left (w.x+w.d) (show 0<2^w.b by omega)
  have atKey {n : ℕ} (l : n≤2^w.b*(w.x+w.d)+w.r) :
      S.locate C 17 n=key C n := v.evaluates h (by omega)
  rw [atKey (by omega),atKey (by omega)] at e
  rw [atKey (by omega),atKey (by omega)] at u
  rw [atKey le_rfl,atKey (by omega)] at z
  rw [atKey (by omega),atKey (by omega)] at t
  have out := (v.residues h).take
  have main : ¬Trap.Eventual (fun n => Occurs (listOf C.table.stream) n) := by
    refine Blocks.obstruction (K:=key C) ?_ ?_ b l le r e u z ?_
    · intro i j q d c
      rw [v.move h _ c,v.move h _ c,q]
    · intro i j q
      rw [←out,←out,Function.comp_apply,Function.comp_apply,q]
    intro eq
    rw [←out,←out] at eq
    exact t (Bool.eq_iff_iff.mpr eq)
  exact ⟨main,Loops.not_gaps (h.run).inc main⟩

end Valid
end Compact

end Greedy.DyadicPair

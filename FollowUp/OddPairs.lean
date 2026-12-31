module

public import FollowUp.BinaryRules
public import Mathlib.Data.Nat.ModEq

/-!
# Positive equal pairs at two odd multipliers

For rules 2p(x+y) and 2q(x+y), every hole is even. The holes divisible
by four are exactly the two scaled copies at factors 4p and 4q.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open ShortGaps Several

def rule (p : ℕ) (hp : Odd p) := weights (2*p) (2*p) (by have := hp.pos; omega)

structure Pair (p q : ℕ) (a : ℕ → ℤ) : Prop where
  left : Odd p
  right : Odd q
  run : Run (rule p left) (rule q right) a

def Hole (a : ℕ → ℤ) (x : ℕ) := 0 < x ∧ ¬ Occurs a x

variable {p q x y : ℕ} {a : ℕ → ℤ}

theorem admissible (hp : Odd p) : Rule (rule p hp) :=
  weights_rule (by have := hp.pos; omega)

theorem slope (hp : Odd p) : (rule p hp).slope = 4*(p:ℤ) := by
  rw [rule,weights_slope]
  omega

theorem value (hp : Odd p) (a : ℕ → ℤ) (j : ℕ) :
    (rule p hp).value a j = 2*(p:ℤ)*S.value a j := by
  rw [rule,weights_value,valS]
  push_cast
  ring

theorem exists_pair (hp : Odd p) (hq : Odd q) : ∃ a, Pair p q a :=
  ⟨_,hp,hq,exists_run (admissible hp).forward (admissible hq).forward⟩

theorem Pair.swap (h : Pair p q a) : Pair q p a :=
  ⟨h.right,h.left,h.run.swap⟩

theorem Pair.unique (h : Pair p q a) {b : ℕ → ℤ} (h' : Pair p q b) : a = b :=
  h.run.unique h'.run

theorem Pair.sources (h : Pair p q a) (pos : 0 < x) :
    Hole a x ↔ Output (rule p h.left) a x ∨ Output (rule q h.right) a x :=
  (and_iff_right pos).trans (h.run.hole (admissible h.left).forward
    (admissible h.right).forward (by omega))

theorem Pair.factor (h : Pair p q a) (o : Output (rule p h.left) a x) :
    ∃ s : ℕ, 0 < s ∧ x=2*p*s ∧ Output S a s := by
  obtain ⟨i,e⟩ := o
  rw [value] at e
  have pos : 0 < S.value a i := by
    rw [valS]
    exact add_pos (h.run.pos i) (h.run.pos (i+1))
  refine ⟨(S.value a i).toNat,by omega,?_,⟨i,by omega⟩⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg pos.le,e]

theorem Pair.generate (h : Pair p q a) (o : Output S a x) :
    Output (rule p h.left) a ↑(2*p*x) := by
  obtain ⟨i,e⟩ := o
  exact ⟨i,by rw [value,e]; push_cast; rfl⟩

theorem Pair.even (h : Pair p q a) (m : Hole a x) : Even x := by
  rcases (h.sources m.1).mp m with o|o
  · obtain ⟨s,_,e,_⟩ := h.factor o
    exact ⟨p*s,by rw [e]; ring⟩
  obtain ⟨s,_,e,_⟩ := h.swap.factor o
  exact ⟨q*s,by rw [e]; ring⟩

theorem Pair.odd_selected (h : Pair p q a) (o : Odd x) : Occurs a x := by
  by_contra no
  exact Nat.not_even_iff_odd.mpr o (h.even ⟨o.pos,no⟩)

theorem Pair.short (h : Pair p q a) (j : ℕ) : a (j+1)-a j ≤ 2 := by
  by_contra! bad
  have pos := h.run.pos j
  have one : Hole a (a j+1).toNat := ⟨by omega,
    h.run.between (i := j) (by omega) (by omega)⟩
  have two : Hole a (a j+2).toNat := ⟨by omega,
    h.run.between (i := j) (by omega) (by omega)⟩
  have := Nat.even_iff.mp (h.even one)
  have := Nat.even_iff.mp (h.even two)
  omega

theorem Pair.bounded (h : Pair p q a) :
    Binary.Bounded (rule p h.left) (rule q h.right) a :=
  ⟨h.run,fun j => le_trans (h.short j) (by decide)⟩

theorem Pair.divide (h : Pair p q a) (o : Output (rule p h.left) a ↑(4*x)) :
    ∃ z, x=p*z ∧ Hole a z := by
  obtain ⟨s,pos,e,u⟩ := h.factor o
  have even : Even (p*s) := ⟨x,by rw [mul_assoc] at e; omega⟩
  have es := (Nat.even_mul.mp even).resolve_left (Nat.not_even_iff_odd.mpr h.left)
  obtain ⟨z,rfl⟩ := es
  have eq : x=p*z := by rw [mul_assoc,mul_add] at e; omega
  have out : Output S a (2*(z:ℤ)) := by
    rw [two_mul,← Nat.cast_add]
    exact u
  exact ⟨z,eq,by omega,((h.bounded.S_even _).mp out).2.1⟩

theorem Pair.propagate (h : Pair p q a) (m : Hole a x) : Hole a (4*p*x) := by
  have pos := m.1
  have hp := h.left.pos
  obtain ⟨i,l,r⟩ := h.run.center h.short (by omega) m.2
  have y : Output S a ↑(2*x) := ⟨i,by rw [valS]; omega⟩
  rw [show 4*p*x=2*p*(2*x) by ring]
  exact (h.sources (by positivity)).mpr (.inl (h.generate y))

theorem Pair.recurrence (h : Pair p q a) (x : ℕ) :
    Hole a (4*x) ↔ (∃ y, x = p*y ∧ Hole a y) ∨ (∃ y, x = q*y ∧ Hole a y) := by
  constructor
  · intro m
    exact ((h.sources m.1).mp m).imp h.divide h.swap.divide
  rintro (⟨y,rfl,u⟩|⟨y,rfl,u⟩) <;> rw [← mul_assoc]
  · exact h.propagate u
  exact h.swap.propagate u

end Greedy.TwoScales

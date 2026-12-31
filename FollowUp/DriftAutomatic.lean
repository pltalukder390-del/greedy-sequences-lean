module

public import FollowUp.DriftColors
public import FollowUp.SuffixObstruction

/-!
# A base-independent nonautomaticity test for first differences
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

def dif (D : ℕ → ℤ) (n : ℕ) := D (n+1)-D n

theorem same_block {t u x : ℕ} (e : ∀ j<x, dif D (t*x+j)=dif D (u*x+j)) :
    block D t x=block D u x := by
  have a (k : ℕ) (b : k≤x) :
      D (t*x+k)-D (t*x)=D (u*x+k)-D (u*x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s := e k (by omega)
      unfold dif at s
      rw [← Nat.add_assoc,← Nat.add_assoc]
      have := ih (by omega)
      omega
  rw [block,block,Nat.succ_mul,Nat.succ_mul]
  exact a x le_rfl

theorem colored_of_output (a : AutomaticOutput r (dif D)) : Colored r D := by
  obtain ⟨hr,σ,fs,M,out,ok⟩ := a
  choose w val using readDigits_surjective hr
  refine ⟨σ,fs,fun i => M.eval (w i),?_⟩
  intro t u e n
  apply same_block
  intro j small
  obtain ⟨ds,_,v⟩ := fixed_suffix hr small
  have same : M.eval (w t++ds)=M.eval (w u++ds) := by
    change M.eval (w t)=M.eval (w u) at e
    unfold DFA.eval at e ⊢
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,e]
  rw [mul_comm t,mul_comm u,← val t,← val u,← v,← v,← ok,← ok,same]

theorem Law.no_output (h : Law s p q C D) (large : Unbounded D) (den : 2≤q) (r : ℕ) :
    ¬AutomaticOutput r (dif D) :=
  fun a => h.no_colors large den a.1 (colored_of_output a)

theorem Law.no_automatic (h : Law s p q C D) (large : Unbounded D) (den : 2≤q)
    {A : ℕ → Prop} {on off : ℤ}
    (hit : ∀ n, A n → dif D n=on) (miss : ∀ n, ¬A n → dif D n=off)
    (r : ℕ) : ¬Automatic r A := by
  classical
  rintro ⟨hr,σ,fs,M,ok⟩
  apply h.no_output large den r
  refine ⟨hr,σ,fs,M,fun c => if c∈M.accept then on else off,?_⟩
  intro ds
  have t := ok ds
  rw [DFA.mem_accepts] at t
  change (if M.eval ds∈M.accept then on else off)=_
  split
  next v => exact (hit _ (t.mp v)).symm
  next v => exact (miss _ (mt t.mpr v)).symm

theorem Law.rigidity (h : Law s p q C D) (u : Unbounded D)
    (a : AutomaticOutput r (dif D)) : q=1 ∧ Common r s := by
  constructor
  · by_contra ne
    exact h.no_output u (by have := h.den; omega) r a
  by_contra nc
  exact h.independent u a.1 nc (colored_of_output a)

end Greedy.Drift

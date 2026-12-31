module

public import FollowUp.EdgeData

/-!
# Verifying a proposed binary prefix from the defining greedy law
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

namespace Binary

structure Sample where
  last : ℕ
  terms : List ℕ
  seeds : Finset ℕ

def Sample.val (c : Sample) (i : ℕ) : ℕ := c.terms[i]?.getD 0

def Sample.ban (c : Sample) (d i : ℕ) := (List.range (i+1)).any
  (fun j => decide (j+d≤i ∧ c.val j+c.val (j+d)=c.val i+1))

def Sample.correct (c : Sample) (d : ℕ) := decide
  (c.val 0=1 ∧ ∀ i ∈ range c.last, c.val (i+1)=c.val i+(if c.ban d i then 2 else 1))

def Sample.kept (c : Sample) (n : ℕ) := (List.range (c.last+1)).any (fun i => decide (c.val i=n))

variable {c : Sample} {d i x : ℕ} {a : ℕ → ℤ}

theorem ban_iff (h : Law 1 1 d a) (g : ∀ j, j≤i → a j=c.val j) :
    c.ban d i=true ↔ Hole a (a i+1) := by
  have := h.pos i
  simp only [Sample.ban,List.any_eq_true,decide_eq_true_eq,List.mem_range,h.mark _ (by omega : 0<a i+1),
    Nat.cast_one,one_mul]
  constructor
  · rintro ⟨j,l,r,t⟩
    exact ⟨j,by rw [g j (by omega),g (j+d) r,g i le_rfl]; omega⟩
  · rintro ⟨j,e⟩
    have := h.pos j
    have u : j+d≤i := h.inc.le_iff_le.mp (by omega)
    rw [g j (by omega),g (j+d) u,g i le_rfl] at e
    exact ⟨j,by omega,u,by omega⟩

theorem terms (h : Law 1 1 d a) (ok : c.correct d=true) (l : i≤c.last) : a i=c.val i := by
  simp only [Sample.correct,decide_eq_true_eq,mem_range] at ok
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      obtain ⟨j,e⟩ := h.initial (x:=1) (by omega) (by simp)
      have := h.inc.monotone (show 0≤j by omega)
      have := h.pos 0
      rw [ok.1]
      omega
    | succ i =>
      have g : ∀ j, j≤i → a j=c.val j := fun j t => ih j (by omega) (by omega)
      have f := g _ le_rfl
      rw [ok.2 i l]
      split
      next e =>
        have := h.jump i ((ban_iff h g).mp e)
        omega
      next e =>
        have m := mt (ban_iff h g).mpr e
        have u := h.walk i 1 (by
          rintro ⟨z,l,r,b⟩
          exact m (by rwa [show a i+1=z by omega]))
        omega

theorem kept_iff (h : Law 1 1 d a) (ok : c.correct d=true) (l : x≤c.val c.last) :
    c.kept x=true ↔ Occurs a x := by
  simp only [Sample.kept,List.any_eq_true,decide_eq_true_eq,List.mem_range,Occurs]
  constructor
  · rintro ⟨i,r,e⟩
    exact ⟨i,by rw [terms h ok (by omega),e]⟩
  · rintro ⟨i,r⟩
    have f := terms h ok (le_refl c.last)
    have k : i≤c.last := h.inc.le_iff_le.mp (by omega)
    rw [terms h ok k] at r
    exact ⟨i,by omega,by omega⟩

end Binary

end Greedy.Lag.Edge

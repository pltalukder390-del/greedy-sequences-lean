module

public import FollowUp.SwitchHeight

/-!
# Propagating equality of two consecutive automaton states
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i k : ℕ} {σ : Type}

def Correct (a : ℕ → ℤ) (M : DFA (Fin (10*L)) σ) : Prop :=
  ∀ ds, ds∈M.accepts ↔ Occurs a (readDigits ds:ℤ)

/-- Witnesses are arbitrary digit words of the prescribed values. In
particular, an appended word need not be the initially selected one. -/
def Sync (a : ℕ → ℤ) (M : DFA (Fin (10*L)) σ) (i k : ℕ) : Prop :=
  ∀ c : Fin 2, ∃ ds dt : List (Fin (10*L)),
    (readDigits ds:ℤ)=mark L a i+1+c.val ∧
    (readDigits dt:ℤ)=mark L a k+1+c.val ∧ M.eval ds=M.eval dt

variable (r : Run (P L h) Q a) {M : DFA (Fin (10*L)) σ} (ok : Correct a M)
include r ok

theorem Sync.same (p : Sync a M i k) : i%2=k%2 := by
  obtain ⟨ds,dt,x,y,e⟩ := p 1
  change (readDigits ds:ℤ)=mark L a i+1+1 at x
  change (readDigits dt:ℤ)=mark L a k+1+1 at y
  have z : (i%2=0 ↔ k%2=0) := by
    rw [← parity r i,← parity r k,
      show mark L a i+2=(readDigits ds:ℤ) by omega,
      show mark L a k+2=(readDigits dt:ℤ) by omega,
      ← ok ds,← ok dt,DFA.mem_accepts,DFA.mem_accepts,e]
  omega

theorem Sync.next (p : Sync a M i k) : Sync a M (J L a i) (J L a k) := by
  have z := p.same r ok
  intro c
  let d : Fin (10*L) := ⟨5*L+1+c.val,by omega⟩
  obtain ⟨ds,dt,x,y,e⟩ := p ⟨i%2,by omega⟩
  change (readDigits ds:ℤ)=mark L a i+1+↑(i%2:ℕ) at x
  change (readDigits dt:ℤ)=mark L a k+1+↑(i%2:ℕ) at y
  rw [z] at y
  refine ⟨ds++[d],dt++[d],?_,?_,?_⟩
  · rw [readDigits_append,dilate r i]
    unfold d
    push_cast at x ⊢
    rw [x]
    ring
  · rw [readDigits_append,dilate r k]
    unfold d
    push_cast at y ⊢
    rw [y]
    ring
  rw [DFA.eval_append_singleton,DFA.eval_append_singleton,e]

theorem Sync.divisible (p : Sync a M i k) (n : ℕ) :
    (2:ℤ)^n ∣ height L a i-height L a k := by
  induction n generalizing i k with
  | zero => simp
  | succ n ih =>
    have z := p.same r ok
    have ei := recurrence r i
    rw [z] at ei
    obtain ⟨u,hu⟩ := ih p
    obtain ⟨v,hv⟩ := ih (p.next r ok)
    have uv : 3*u=2*v := by
      apply mul_left_cancel₀ (show (2:ℤ)^n≠0 by exact (Int.pow_pos (by decide)).ne')
      linarith only [ei,recurrence r k,hu,hv]
    refine ⟨u/2,?_⟩
    rw [hu,pow_succ,mul_assoc]
    exact congrArg ((2:ℤ)^n*·) (by omega)

theorem Sync.equal (p : Sync a M i k) : height L a i=height L a k := by
  let D := height L a i-height L a k
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (p.divisible r ok D.natAbs)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

end Greedy.Switch

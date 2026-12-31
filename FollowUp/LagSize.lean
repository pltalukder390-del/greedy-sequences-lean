module

public import FollowUp.LagLetters
public import FollowUp.LagTables

/-!
# The exact sizes from lag two up to the critical lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

variable {a : ℕ → ℤ} {t d k : ℕ} {e : Bool}

theorem Law.under (p : Law t t d a) (pk : 1 ≤ k) (hk : k<t)
    (dk : d=2*k+parity e) : Minimal a (2*t) (if d=2 then 6 else 7) := by
  have sys : System t a (key a t false) (shortStep e t k) :=
    ⟨by omega,by simp [key],p.output _,fun n s _ r => p.short_trans pk hk dk n s r⟩
  let b := t-k-1
  have eq : k+b+1=t := by unfold b; omega
  have h := short_similar (shrink k b) e
  rw [eq] at h
  have g : 1 ≤ cut k b := by have := (shrink k b).x; omega
  have c := small_certificates e _ _ g (cut_le k b).1 (cut_le b k).1
  have m := h.minimal sys c
  have r : (if e || decide (cut k b ≠ 1) then 7 else 6 : ℕ) = if d=2 then 6 else 7 := by
    have := (shrink k b).x
    cases e
    · simp [parity] at dk ⊢
      split <;> split <;> omega
    · simp [parity] at dk ⊢
      omega
  rwa [r] at m

theorem Law.critical (p : Law t t d a) (pt : 2 ≤ t)
    (dk : d=2*t) : Minimal a (2*t) (if t=2 then 11 else 10) := by
  have sys : System t a (key a t true) (wideStep t) :=
    ⟨by omega,by simp [key],p.output _,fun n s _ r => p.wide_trans pt dk n s r⟩
  let b := t-2
  have eq : 1+b+1=t := by unfold b; omega
  have h := shrink 1 b
  have v : cut 1 b=1 := by have := h.x; omega
  rw [v] at h
  have g := wide_similar h
  rw [eq] at g
  have c := big_certificates (1+cut b 1+1) (by omega) (by unfold cut; omega)
  have m := g.minimal sys c
  have r : (if 1+cut b 1+1=2 then 11 else 10 : ℕ) = if t=2 then 11 else 10 := by
    have := h.y
    split <;> split <;> omega
  rwa [r] at m

end Greedy.Lag

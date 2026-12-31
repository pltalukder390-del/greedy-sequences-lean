module

public import FollowUp.NineTrace

/-!
# Variable-length memory and pending exclusions have exact meanings
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {n k : ℕ}

theorem bit_read (h : Trace p s) (e : k<(s n).width) :
    (s n).past.testBit k=true ↔ k<n ∧ (s (n-(k+1))).take=true := by
  induction n generalizing k with
  | zero =>
    rw [h.start.2.2.2.2.1]
    simp
  | succ n ih =>
    obtain ⟨w,f,_⟩ := (h.link n).2.2.2.2
    rw [f,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.testBit_bit_succ,ih (by omega)]
      rw [show n+1-(k+1+1)=n-(k+1) by omega,Nat.succ_lt_succ_iff]

theorem old (h : Trace p s) (l : (s n).active p) (w : 0<(s n).back p) :
    (s n).past.testBit (((s n).back p).toNat-1)=true ↔
    ∃ y : ℕ, y<n ∧ (s y).take=true ∧ (y:ℤ)=(n:ℤ)-(s n).back p := by
  have := (h.ok n).2.2.2 l
  rw [h.bit_read (by omega)]
  constructor
  · rintro ⟨t,m⟩
    exact ⟨n-(((s n).back p).toNat-1+1),by omega,m,by omega⟩
  rintro ⟨y,t,m,e⟩
  exact ⟨by omega,by rwa [show n-(((s n).back p).toNat-1+1)=y by omega]⟩

theorem emit (c : Cell) (p : Spec) (k : ℕ) :
    (c.ticket p).testBit k=true ↔ c.take=true ∧ c.active p ∧ -(c.back p)=1+(k:ℤ) := by
  unfold Cell.ticket
  split
  next e =>
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    obtain ⟨t,b,m⟩ := e
    rw [and_iff_right t,and_iff_right b]
    omega
  next e =>
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨t,b,m⟩
    exact e ⟨t,b,by omega⟩

theorem pending (h : Trace p s) (n k : ℕ) :
    (s n).todo.testBit k=true ↔
    ∃ y : ℕ, y<n ∧ (s y).take=true ∧ (s y).active p ∧ (y:ℤ)-(s y).back p=n+(k:ℤ) := by
  induction n generalizing k with
  | zero =>
    rw [h.start.2.2.2.2.2]
    simp
  | succ n ih =>
    rw [(h.link n).2.2.2.2.2.2,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_div_two,
      emit,ih]
    constructor
    · rintro (⟨y,l,t,b,g⟩|⟨t,b,g⟩)
      · exact ⟨y,by omega,t,b,by omega⟩
      exact ⟨n,by omega,t,b,by omega⟩
    rintro ⟨y,l,t,b,g⟩
    rcases lt_or_eq_of_le (show y≤n by omega) with u|rfl
    · exact Or.inl ⟨_,u,t,b,by omega⟩
    exact Or.inr ⟨t,b,by omega⟩

end Trace

end Greedy.Ternary

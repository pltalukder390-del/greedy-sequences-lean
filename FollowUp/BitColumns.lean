module

public import FollowUp.CenterTest

/-!
# Parallel enumeration of Boolean assignments

Column j contains the j-th truth value in each of 2^k assignments. An
assignment corresponds to one bit of every natural number in the test.
All operations are on unbounded natural numbers.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Columns

def full (k : ℕ) : ℕ := 2^(2^k)-1

def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, j =>
    if j=k then full k <<< (2^k)
    else column k j ||| (column k j <<< (2^k))

variable {k i j : ℕ}

theorem full_bit (h : i < 2^k) : (full k).testBit i = true := by
  simp [full,Nat.testBit_two_pow_sub_one,h]

theorem outside (hi : 2^k ≤ i) (j : ℕ) : (column k j).testBit i = false := by
  induction k generalizing i with
  | zero => simp [column]
  | succ k ih =>
    rw [pow_succ] at hi
    have l := ih (show 2^k ≤ i by omega)
    have r := ih (show 2^k ≤ i-2^k by omega)
    by_cases eq : j=k
    · simp [column,eq,full,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
        show ¬ i-2^k < 2^k by omega]
    simp [column,eq,Nat.testBit_shiftLeft,Nat.testBit_or,l,r]

theorem assignment (k : ℕ) (want : ℕ → Bool) :
    ∃ i < 2^k, ∀ j < k, (column k j).testBit i = want j := by
  induction k with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨i,hi,ok⟩ := ih
    cases e : want k with
    | false =>
      refine ⟨i,by rw [pow_succ]; omega,?_⟩
      intro j hj
      by_cases eq : j=k
      · simp [column,eq,Nat.testBit_shiftLeft,e,show ¬ i ≥ 2^k by omega]
      simp [column,eq,Nat.testBit_shiftLeft,Nat.testBit_or,show ¬ i ≥ 2^k by omega,
        ok j (by omega)]
    | true =>
      refine ⟨i+2^k,by rw [pow_succ]; omega,?_⟩
      intro j hj
      have ge : i+2^k ≥ 2^k := by omega
      by_cases eq : j=k
      · simp [column,eq,Nat.testBit_shiftLeft,e,ge,full_bit hi]
      simp [column,eq,Nat.testBit_shiftLeft,Nat.testBit_or,ge,outside ge j,ok j (by omega)]

abbrev Bits := List ℕ

def read (i : ℕ) : Bits → ℕ
  | [] => 0
  | a::t => (a.testBit i).toNat + 2 * read i t

def add : Bits → Bits → ℕ → Bits
  | a::s,b::t,c =>
    (a ^^^ b ^^^ c) :: add s t ((a &&& b) ||| ((a ^^^ b) &&& c))
  | _,_,_ => []

def different : Bits → Bits → ℕ
  | a::s,b::t => (a ^^^ b) ||| different s t
  | _,_ => 0

theorem adder (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      (a ^^ b ^^ c).toNat + 2*((a && b) || ((a ^^ b) && c)).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem add_length (s t : Bits) (e : s.length=t.length) (c : ℕ) :
    (add s t c).length = s.length := by
  induction s generalizing t c with
  | nil => simp [add]
  | cons a s ih =>
    cases t with
    | nil => simp at e
    | cons b t =>
      simp only [List.length_cons,Nat.succ_inj] at e
      simp [add,ih t e]

theorem add_read (i : ℕ) (s t : Bits) (e : s.length=t.length) (c : ℕ)
    (small : read i s + read i t + (c.testBit i).toNat < 2^s.length) :
    read i (add s t c) = read i s + read i t + (c.testBit i).toNat := by
  induction s generalizing t c with
  | nil =>
    have eq : t=[] := List.length_eq_zero_iff.mp e.symm
    simp [eq,read] at small
    simp [add,eq,read,small]
  | cons a s ih =>
    cases t with
    | nil => simp at e
    | cons b t =>
      simp only [List.length_cons,Nat.succ_inj] at e
      have q := adder (a.testBit i) (b.testBit i) (c.testBit i)
      simp only [read,List.length_cons,pow_succ] at small
      rw [add,read,ih t e _ (by simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]; omega)]
      simp only [read,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
      omega

theorem different_read (i : ℕ) (s t : Bits) (e : s.length=t.length) :
    (different s t).testBit i = true ↔ read i s ≠ read i t := by
  induction s generalizing t with
  | nil =>
    have eq : t=[] := List.length_eq_zero_iff.mp e.symm
    simp [different,eq,read]
  | cons a s ih =>
    cases t with
    | nil => simp at e
    | cons b t =>
      simp only [List.length_cons,Nat.succ_inj] at e
      rw [different,Nat.testBit_or,Bool.or_eq_true,ih t e,Nat.testBit_xor,read,read]
      cases a.testBit i <;> cases b.testBit i <;> simp <;> omega

end Greedy.Columns

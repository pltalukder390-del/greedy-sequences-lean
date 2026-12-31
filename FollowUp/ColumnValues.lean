module

public import FollowUp.CenterCircuit

/-!
# Reading one assignment of the simultaneous test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Columns

def Models (i : ℕ) (s : Bits) (x : ℤ) : Prop :=
  s.length = 7 ∧ (read i s:ℤ) = x

variable {i m n : ℕ} {s t : Bits} {x y : ℤ}

theorem Models.add (a : Models i s x) (b : Models i t y) (hi : x+y < 128) :
    Models i (plus s t) (x+y) := by
  have e := a.1.trans b.1.symm
  have eq := add_read i s t e 0 (by simp [a.1]; have := a.2; have := b.2; omega)
  refine ⟨(add_length s t e 0).trans a.1,?_⟩
  simp [plus,eq,a.2,b.2]

theorem read_zero (i : ℕ) : Models i zero 0 := by
  exact ⟨rfl,by simp [read,zero]⟩

theorem read_one (hi : i < 2^(4*m)) : Models i (one m) 1 := by
  exact ⟨rfl,by simp [read,one,full_bit hi]⟩

theorem Models.step (a : Models i s x) (hi : i < 2^(4*m)) (bound : x < 127) :
    Models i (next m s) (x+1) := a.add (read_one hi) (by omega)

theorem Models.apart (a : Models i s x) (b : Models i t y) (ne : x ≠ y) :
    (different s t).testBit i = true := by
  rw [different_read _ _ _ (a.1.trans b.1.symm)]
  have := a.2
  have := b.2
  omega

theorem Models.same (a : Models i s x) (b : Models i t y) (hi : i < 2^(4*m)) (eq : x=y) :
    (equal m s t).testBit i = true := by
  have bit : (different s t).testBit i = false := by
    rw [← Bool.not_eq_true,different_read _ _ _ (a.1.trans b.1.symm)]
    have := a.2
    have := b.2
    omega
  simp [equal,Nat.testBit_xor,full_bit hi,bit]

theorem Models.greater (a : Models i s x) (b : Models i t y) (hi : i < 2^(4*m))
    (lo : y < x) (up : x ≤ y+3) (small : y ≤ 4) :
    (bigger m s t).testBit i = true := by
  have h1 := b.step hi (by omega)
  have h2 := h1.step hi (by omega)
  have h3 := h2.step hi (by omega)
  simp only [bigger,Nat.testBit_or,Bool.or_eq_true]
  rcases (show x=y+1 ∨ x=y+1+1 ∨ x=y+1+1+1 by omega) with eq|eq|eq
  · exact Or.inl (Or.inl (a.same h1 hi eq))
  · exact Or.inl (Or.inr (a.same h2 hi eq))
  exact Or.inr (a.same h3 hi eq)

theorem every_bit (hi : i < 2^(4*m)) (p : ℕ → ℕ)
    (ok : ∀ j < n, (p j).testBit i = true) : (every m p n).testBit i = true := by
  induction n with
  | zero => exact full_bit hi
  | succ n ih =>
    rw [every,Nat.testBit_and,ih (fun j hj => ok j (by omega)),ok n (by omega)]
    rfl

theorem some_bit (p : ℕ → ℕ) {j : ℕ} (lt : j < n)
    (ok : (p j).testBit i = true) : (someAt p n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [someAt,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h|rfl
    · exact Or.inl (ih h)
    exact Or.inr ok

theorem inputs (m : ℕ) (v : ℕ → ℤ) (hv : ∀ j < 2*m, 1 ≤ v j ∧ v j ≤ 4) :
    ∃ i < 2^(4*m), ∀ j < 2*m, Models i (input m j) (v j) := by
  let want (k : ℕ) := if k%2=0 then decide (v (k/2) = 2 ∨ v (k/2) = 4)
    else decide (3 ≤ v (k/2))
  obtain ⟨i,hi,e⟩ := assignment (4*m) want
  refine ⟨i,hi,?_⟩
  intro j hj
  obtain ⟨lo,up⟩ := hv j hj
  have a := e (2*j) (by omega)
  have b := e (2*j+1) (by omega)
  simp only [want,show (2*j)%2=0 by omega,show (2*j)/2=j by omega,
    show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega] at a b
  rw [← sub_add_cancel (v j) 1]
  apply Models.add _ (read_one hi) (by omega)
  refine ⟨rfl,?_⟩
  rcases (show v j=1 ∨ v j=2 ∨ v j=3 ∨ v j=4 by omega) with h|h|h|h <;>
    simp [read,a,b,h]

end Greedy.Columns

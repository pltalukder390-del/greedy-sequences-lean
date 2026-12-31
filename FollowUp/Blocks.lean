module

public import FollowUp.DecimalAuto

/-!
# Holes in decimal blocks for m = 3

Only positions 4 and 7 can be absent. Their joint contribution
is the next membership bit plus an extra term in one residue class.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal.Count
open Several

variable {a : ℕ → ℤ}

noncomputable def bit (a : ℕ → ℤ) (n : ℕ) : ℤ := by
  classical
  exact if Occurs a n then 0 else 1

noncomputable def zeroBit (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n%3 = 0 then bit a n else 0

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f (n+1)

noncomputable def H (a : ℕ → ℤ) := total (bit a)
noncomputable def Z (a : ℕ → ℤ) := total (zeroBit a)

theorem H_succ (a : ℕ → ℤ) (n : ℕ) : H a (n+1) = H a n + bit a (n+1) := by
  rw [H,total]

theorem Z_succ (a : ℕ → ℤ) (n : ℕ) : Z a (n+1) = Z a n + zeroBit a (n+1) := by
  rw [Z,total]

theorem pos_bit (a : ℕ → ℤ) (n : ℕ) :
    0 ≤ zeroBit a n ∧ zeroBit a n ≤ bit a n ∧ bit a n ≤ 1 := by
  unfold zeroBit bit
  split_ifs <;> omega

theorem ordinary (h : Process 3 a) (n : ℕ) (pos : 0 < n)
    (ne : ¬ End (n:ℤ)) : bit a n = 0 := by
  unfold bit
  rw [ite_eq_left (hit (by decide) h (by omega) ne)]

theorem vanishes (h : Process 3 a) (n r : ℕ) (lo : 0 < r) (hi : r ≤ 10)
    (f : r ≠ 4) (s : r ≠ 7) :
    bit a (10*n+r) = 0 ∧ zeroBit a (10*n+r) = 0 := by
  have z := ordinary h (10*n+r) (by omega) (by unfold End; omega)
  exact ⟨z,by simp [zeroBit,z]⟩

theorem bit4 (h : Process 3 a) (n : ℕ) :
    bit a (10*n+4) = if n = 0 then 0 else bit a n := by
  have e : ¬ Occurs a ↑(10*n+4) ↔ 0 < n ∧ ¬ Occurs a ↑n := by
    push_cast
    rw [miss4 (by decide) h (by omega)]
    norm_cast
  unfold bit
  by_cases z : n = 0
  · have yes : Occurs a ↑(10*n+4) := by
      by_contra no
      have := (e.mp no).1
      omega
    rw [ite_eq_left yes,ite_eq_left z]
  have eq := not_iff_not.mp (e.trans (and_iff_right (by omega)))
  rw [ite_eq_right z]
  by_cases yes : Occurs a n
  · rw [ite_eq_left (eq.mpr yes),ite_eq_left yes]
  rw [ite_eq_right (mt eq.mp yes),ite_eq_right yes]

theorem block_bits (h : Process 3 a) (n : ℕ) :
    bit a (10*n+4) + bit a (10*n+7) =
    (if n = 0 then 0 else 1-bit a (n+1)) +
      (if n%30 = 3 then bit a (n+1) else 0) := by
  have e : ¬ Occurs a ↑(10*n+7) ↔ (Occurs a n ∧ Occurs a ↑(n+1)) ∨ n%30 = 3 := by
    push_cast
    rw [miss7 (by decide) h (by omega),extra_mod (by decide) n,Duo]
  rw [bit4 h]
  have t : bit a (10*n+7) = 1 ↔ (Occurs a n ∧ Occurs a ↑(n+1)) ∨ n%30 = 3 := by
    rw [← e]
    simp [bit]
  have le := (pos_bit a (10*n+7)).2.2
  have ge := (pos_bit a (10*n+7)).1.trans (pos_bit a (10*n+7)).2.1
  by_cases z : n = 0
  · have no : ¬ Occurs a n := by
      rintro ⟨j,u⟩
      have := h.pos j
      omega
    have ne : n%30 ≠ 3 := by omega
    have d : bit a (10*n+7) ≠ 1 := by simp [t,no,ne]
    rw [ite_eq_left z,ite_eq_left z,ite_eq_right ne]; omega
  rw [ite_eq_right z,ite_eq_right z]
  by_cases y : Occurs a n
  · have b : bit a n = 0 := by simp [bit,y]
    rw [b]
    by_cases w : Occurs a ↑(n+1)
    · have d := t.mpr (.inl ⟨y,w⟩)
      have z' : bit a (n+1) = 0 := by unfold bit; rw [ite_eq_left w]
      rw [z',d]; split <;> omega
    have o : bit a (n+1) = 1 := by unfold bit; rw [ite_eq_right w]
    rw [o]
    by_cases u : n%30 = 3
    · rw [ite_eq_left u,t.mpr (.inr u)]; omega
    have d : bit a (10*n+7) ≠ 1 := fun t' => (t.mp t').elim (fun d => w d.2) u
    rw [ite_eq_right u]; omega
  have v := ends (by decide) h (by omega) y
  unfold End at v
  have u : n%30 ≠ 3 := by omega
  have next := ordinary h (n+1) (by omega) (by unfold End; omega)
  have d : bit a (10*n+7) ≠ 1 := by simp [t,y,u]
  have b : bit a n = 1 := by simp [bit,y]
  rw [ite_eq_right u,b,next]; omega

theorem decade_sum (f : ℕ → ℤ) (n : ℕ)
    (z : ∀ r, 0 < r → r ≤ 10 → r ≠ 4 → r ≠ 7 → f (10*n+r) = 0) :
    total f (10*(n+1)) = total f (10*n) + (f (10*n+4)+f (10*n+7)) := by
  rw [show 10*(n+1) = 10*n+10 by omega]
  have step (i : ℕ) : total f (10*n+(i+1)) =
      total f (10*n+i)+f (10*n+(i+1)) := by rw [← Nat.add_assoc,total]
  have v (r : ℕ) (hr : 0 < r ∧ r ≤ 10 ∧ r ≠ 4 ∧ r ≠ 7) :=
    z r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  rw [step 9,step 8,step 7,step 6,step 5,step 4,step 3,step 2,step 1,step 0]
  norm_num only [Nat.reduceAdd,Nat.add_zero]
  have := v 1 (by decide); have := v 2 (by decide); have := v 3 (by decide)
  have := v 5 (by decide); have := v 6 (by decide); have := v 8 (by decide)
  have := v 9 (by decide); have := v 10 (by decide)
  omega

theorem H_block (h : Process 3 a) (n : ℕ) :
    H a (10*(n+1)) = H a (10*n) +
      ((if n = 0 then 0 else 1-bit a (n+1)) +
        (if n%30 = 3 then bit a (n+1) else 0)) := by
  unfold H
  rw [decade_sum _ n (fun r l u f s => (vanishes h n r l u f s).1),block_bits h]

theorem Z_block (h : Process 3 a) (n : ℕ) :
    Z a (10*(n+1)) = Z a (10*n) +
      (if (n+1)%3 = 0 then 1-bit a (n+1) else 0) := by
  unfold Z
  rw [decade_sum _ n (fun r l u f s => (vanishes h n r l u f s).2)]
  unfold zeroBit
  by_cases v : (n+1)%3 = 0
  · rw [ite_eq_left (by omega : (10*n+4)%3 = 0),ite_eq_left (by omega : (10*n+7)%3 = 0),
      ite_eq_left v,block_bits h,ite_eq_right (by omega : n ≠ 0),
      ite_eq_right (by omega : n%30 ≠ 3),add_zero]
  rw [ite_eq_right (by omega : (10*n+4)%3 ≠ 0),ite_eq_right (by omega : (10*n+7)%3 ≠ 0),
    ite_eq_right v,add_zero]

end Greedy.Decimal.Count

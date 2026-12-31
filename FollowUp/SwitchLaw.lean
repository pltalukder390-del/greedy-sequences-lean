module

public import FollowUp.MixedExist

/-!
# Two sparse and signed rules for Conjecture 7.9
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

def P (L : ℕ) (h : 5≤L) := weights (5*L) (5*L) (by omega)

def Q : Form where
  d := 3
  c i := if i=0 then 3 else if i=1 then -6 else 0
  last := 4
  last_ne := by decide

def b (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ := L*(a i+a (i+1))

def mark (L : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ := 5*b L a i

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j : ℕ} {x : ℤ}

theorem ppos (h : 5≤L) : Positive (P L h) := by
  refine ⟨Nat.zero_lt_one,?_,?_,?_⟩
  · change (0:ℤ)<↑(5*L:ℕ); omega
  · change (0:ℤ)<↑(5*L:ℕ); omega
  intro i _
  exact Int.natCast_nonneg _

theorem sums (h : 5≤L) :
    (P L h).slope=10*(L:ℤ) ∧ Q.slope=1 := by
  constructor
  · rw [P,weights_slope]
    omega
  simp [Form.slope,Q,sum_range_succ]

theorem exists_unique (h : 5≤L) : ∃! a, Run (P L h) Q a :=
  unique_survival (positive_room (ppos h)) (by decide)

theorem pval (h : 5≤L) (a : ℕ → ℤ) (i : ℕ) :
    (P L h).value a i=mark L a i := by
  rw [P,weights_value,mark,b]
  push_cast
  ring

theorem qtrial (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    Q.trial a k x=3*a k-6*a (k+1)+4*x := by
  simp [Form.trial,Q,sum_range_succ]
  ring

variable (r : Run (P L h) Q a)
include r

theorem b_low (i : ℕ) : 15≤b L a i := by
  have u := r.pos i
  have v := r.inc (show i<i+1 by omega)
  exact (show (15:ℤ)≤(L:ℤ)*3 by omega).trans
    (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg L))

theorem b_gap (ij : i<j) : b L a i+10≤b L a j := by
  have u := r.inc ij
  have v := r.inc (show i+1<j+1 by omega)
  have d := mul_le_mul_of_nonneg_left
    (show a i+a (i+1)+2≤a j+a (j+1) by omega) (Int.natCast_nonneg L)
  rw [mul_add] at d
  unfold b
  omega

theorem apart (ij : i<j) : mark L a i+50≤mark L a j := by
  unfold mark
  have := b_gap r ij
  omega

theorem missing (j i : ℕ) : mark L a j≠a i := by
  rw [← pval h]
  exact r.avoids Nat.zero_lt_one j i

theorem pass (lo : a i<x) (ok : ∀ j, mark L a j≠x) : Allowed (P L h) a (i+1) x := by
  have fwd : Forward (P L h) := weights_forward (by omega)
  refine (fwd.allowed r.inc r.pos lo).mpr ?_
  intro j _
  rw [pval]
  exact ok j

theorem initial : a 0=1 ∧ a 1=2 ∧ a 2=3 := by
  have ok (x : ℤ) (hx : x≤3) (j : ℕ) : mark L a j≠x := by
    unfold mark
    have := b_low r j
    omega
  have inactive (n : ℕ) (hn : n<3) (t : ℤ) : Allowed Q a n t := by
    intro k hk
    change k+3=n at hk
    omega
  have e := r.first
  have e1 : a 1=2 := by
    have := r.inc (show 0<1 by decide)
    have : a 1≤2 := r.least 0 2 (by omega) (pass r (by omega) (ok 2 (by decide)))
      (inactive _ (by decide) _)
    omega
  have := r.inc (show 1<2 by decide)
  have : a 2≤3 := r.least 1 3 (by omega) (pass r (by omega) (ok 3 (by decide)))
    (inactive _ (by decide) _)
  exact ⟨e,e1,by omega⟩

end Greedy.Switch

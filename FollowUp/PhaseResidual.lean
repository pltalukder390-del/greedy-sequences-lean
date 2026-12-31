module

public import FollowUp.PhaseGrid

/-!
# Exact signed remainder at a dilation of the input
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

def remainder (L : ℕ) (a : ℕ → ℤ) (n : ℕ) :=
  2*below a (10*L*n)-3*below a n-8*(L:ℤ)*n

def mid (a : ℕ → ℤ) (i n : ℕ) : ℤ := 2*(n:ℤ)-a i-a (i+1)

def rule (L i : ℕ) (v : ℤ) : ℤ :=
  if v≤0 then 1-↑(i%2:ℕ) else 3+↑(i%2:ℕ)-
    (if i%2=1 ∧ L=5 ∧ v=1 then 2 else 0)

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}

theorem remainder_def (L : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    remainder L a n=bonus a (2*L*n)-3*below a n := by
  rw [remainder,bonus,show 5*(2*L*n)=10*L*n by ring]
  push_cast
  ring

theorem cleared (L : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    2*disc L a (10*L*n)-3*disc L a n=(100*(L:ℤ)-15)*remainder L a n := by
  unfold disc remainder
  push_cast
  ring

theorem offset_eq (L : ℕ) (a : ℕ → ℤ) (i n : ℕ) :
    (↑(2*L*n:ℕ):ℤ)-b L a i=L*mid a i n := by
  rw [b,mid]
  push_cast
  ring

variable (r : Run (P L h) Q a)
include r

theorem far_left (lo : a i<n) (lt : j<i) :
    b L a j+9≤(↑(2*L*n:ℕ):ℤ) := by
  have u := r.inc lt
  have v := r.inc.monotone (show j+1≤i by omega)
  have mul := mul_le_mul_of_nonneg_left
    (show a j+a (j+1)+3≤2*(n:ℤ) by omega) (Int.natCast_nonneg L)
  unfold b
  push_cast
  linarith

theorem far_right (hi : (n:ℤ)≤a (i+1)) :
    (↑(2*L*n:ℕ):ℤ)<b L a (i+1) := by
  have more := r.inc (show i+1<i+1+1 by omega)
  have mul := mul_le_mul_of_nonneg_left
    (show 2*(n:ℤ)+1≤a (i+1)+a (i+1+1) by omega) (Int.natCast_nonneg L)
  unfold b
  push_cast
  linarith

theorem exact_remainder (lo : a i<n) (hi : (n:ℤ)≤a (i+1)) :
    remainder L a n=rule L i (mid a i n) := by
  have e := offset_eq L a i n
  rw [remainder_def, counted r lo hi,rule]
  by_cases lower : mid a i n≤0
  · have zp := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg L) lower
    have xp : 5≤2*L*n := by
      have pos := r.pos i
      exact (show 5≤2*L by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [ite_eq_left lower,prior_grid r (i:=i) xp (by omega) (fun _ l => far_left r lo l)]
    omega
  have mul := mul_le_mul_of_nonneg_left
    (show 1≤mid a i n by omega) (Int.natCast_nonneg L)
  rw [mul_one] at mul
  have iff5 : (↑(2*L*n:ℕ):ℤ)=b L a i+5 ↔ L=5 ∧ mid a i n=1 := by
    constructor
    · intro g
      have eq : L=5 := by omega
      have f : (L:ℤ)*mid a i n=5 := by omega
      rw [eq] at f
      change 5*mid a i n=5 at f
      exact ⟨eq,by omega⟩
    rintro ⟨v,w⟩
    rw [w,mul_one] at e
    omega
  rw [ite_eq_right lower,after_grid r (by omega) (far_right r hi)]
  simp only [iff5]
  omega

theorem remainder_one : remainder L a 1=4 := by
  rw [remainder_def]
  have z : below a 1=0 := by simp [below,countTerms]
  have e : (↑(2*L*1:ℕ):ℤ)<b L a 0 := by
    obtain ⟨t,v,_⟩ := initial r
    unfold b
    change _<(L:ℤ)*(a 0+a 1)
    rw [t,v]
    omega
  rw [z,initial_grid r (by omega) e]
  omega

end Greedy.Switch.Phase

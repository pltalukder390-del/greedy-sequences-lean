module

public import FollowUp.WideFrequency

/-!
# Quantitative separation of two periodic subblocks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Local
variable {f g : ℕ → Bool} {a n u v l : ℕ}

def mismatch (f g : ℕ → Bool) (i : ℕ) := xor (f i) (g i)

def shiftedWord (r : ℕ) (i : ℕ) := pattern (r+i)

def compareWord (r : ℕ) := mismatch pattern (shiftedWord r)

theorem cycle_compare (r : ℕ) : cyclic (compareWord r) 26 := by
  intro i
  unfold compareWord mismatch shiftedWord
  rw [period i,←add_assoc,period (r+i)]

theorem separated_small : ∀ r : Fin 26, r.val%13≠0 →
    10≤total (compareWord r.val) 0 26 := by decide +kernel

theorem separated (r : ℕ) (h : r%13≠0) : 10≤total (compareWord r) 0 26 := by
  have eq : compareWord r=compareWord (r%26) := by
    funext i
    unfold compareWord mismatch shiftedWord pattern
    rw [Nat.mod_add_mod]
  rw [eq]
  exact separated_small ⟨r%26,by omega⟩ (show (r%26)%13≠0 by omega)

theorem times_three (k : ℕ) : (3*2^k)%13≠0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,←mul_assoc]
    omega

theorem within (f : ℕ → Bool) (p : a≤u) (b : u+l≤a+n) :
    total f u l≤total f a n := by
  have w := split f a (u-a) (l+(n-(u-a+l)))
  rw [show u-a+(l+(n-(u-a+l)))=n by omega,show a+(u-a)=u by omega,split f u] at w
  omega

theorem disjoint (f : ℕ → Bool) (c : u+l≤v) (b : v+l≤n) :
    total f u l+total f v l≤total f 0 n := by
  have w := split f 0 v (n-v)
  rw [Nat.add_sub_of_le (by omega : v≤n),zero_add] at w
  rw [w]
  exact Nat.add_le_add (within _ (by omega) (by omega)) (within _ le_rfl (by omega))

/-- A mismatch of the two reference blocks forces an error against
any word that agrees at the two positions. -/
theorem force {r t : ℕ} (p : ∀ i<l, f (u+i)=pattern (t+i))
    (q : ∀ i<l, f (v+i)=pattern (r+(t+i)))
    (h : ∀ i<l, g (u+i)=g (v+i)) :
    total (compareWord r) t l≤total (mismatch f g) u l+total (mismatch f g) v l := by
  unfold total
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i m
  have b := mem_range.mp m
  simp only [compareWord,mismatch,shiftedWord,p i b,q i b,h i b]
  cases pattern (t+i) <;> cases pattern (r+(t+i)) <;> cases g (v+i) <;> decide

end Local

end Greedy.DyadicPair

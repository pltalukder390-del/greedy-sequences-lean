module

public import FollowUp.RaysResidue

/-!
# A dyadic residue prescribes an entire finite word of errors
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def Reads (L : ℕ) (a : ℕ → ℤ) (n : ℕ) : List (Fin 2) → Prop
  | [] => True
  | x::xs => remainder L a n=firstDigit L+x.val ∧ Reads L a (10*L*n) xs

def Covers (L : ℕ) (a : ℕ → ℤ) (N W m : ℕ) : Prop :=
  ∀ w : List (Fin 2), w.length=m → ∃ n, N≤n ∧ n<N+W ∧ Reads L a n w

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {xs : List (Fin 2)} {x : Fin 2}

theorem reads_iff : Reads L a n xs ↔
    ∀ j : ℕ, ∀ h : j<xs.length,
      remainder L a ((10*L)^j*n)=firstDigit L+(xs[j]'h).val := by
  induction xs generalizing n with
  | nil => simp [Reads]
  | cons x xs ih =>
    rw [Reads,ih]
    constructor
    · rintro ⟨e,f⟩ j l
      cases j with
      | zero => simpa using e
      | succ j =>
        rw [pow_succ,mul_assoc]
        exact f j (by simpa using l)
    intro f
    constructor
    · have e := f 0 (by simp)
      rw [pow_zero,one_mul] at e
      exact e
    intro j l
    have e := f (j+1) (by simpa using l)
    rw [pow_succ,mul_assoc] at e
    exact e

theorem same_residue (p : Reads L a n xs) (q : Reads L a k xs) :
    (2:ℤ)^xs.length ∣ disc L a n-disc L a k := by
  induction xs generalizing n k with
  | nil => simp
  | cons x xs ih =>
    rw [Reads] at p q
    have z := ih p.2 q.2
    have u := cleared L a n
    have v := cleared L a k
    rw [p.1] at u
    rw [q.1] at v
    have co : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
    apply co.pow_left.dvd_of_dvd_mul_left
    rw [show 3*(disc L a n-disc L a k)=
      2*(disc L a (10*L*n)-disc L a (10*L*k)) by omega,List.length_cons,pow_succ']
    exact mul_dvd_mul_left 2 z

theorem force_step {z y : ℤ} (d : (2:ℤ)^(m+1) ∣
      3*y-(2*z-(100*L-15)*(firstDigit L+x.val)))
    (b : (2:ℤ)^(m+1) ∣ disc L a n-y)
    (u : remainder L a n=firstDigit L ∨ remainder L a n=firstDigit L+1) :
    remainder L a n=firstDigit L+x.val ∧ (2:ℤ)^m ∣ disc L a (10*L*n)-z := by
  have f : (2:ℤ)^(m+1) ∣
      3*disc L a n-(2*z-(100*L-15)*(firstDigit L+x.val)) := by
    convert dvd_add (dvd_mul_of_dvd_right b (3:ℤ)) d using 1
    ring
  rw [pow_succ'] at f
  have c := cleared L a n
  have even : (2:ℤ) ∣ (100*L-15)*(remainder L a n-(firstDigit L+x.val)) := by
    have g := dvd_trans (dvd_mul_right (2:ℤ) ((2:ℤ)^m)) f
    obtain ⟨i,e⟩ := g
    refine ⟨disc L a (10*L*n)-z-i,?_⟩
    linarith only [e,c]
  have co : IsCoprime (2:ℤ) (100*L-15) :=
    ⟨8-50*(L:ℤ),1,by ring⟩
  have := co.dvd_of_dvd_mul_left even
  have eq : remainder L a n=firstDigit L+x.val := by omega
  rw [eq] at c
  refine ⟨eq,?_⟩
  apply (Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp
  convert f using 1
  linarith only [c]

variable (r : Run (P L h) Q a)
include r

theorem force_word (xs : List (Fin 2)) :
    ∃ z : ℤ, ∀ n : ℕ, Good L a n → (2:ℤ)^xs.length ∣ disc L a n-z → Reads L a n xs := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ => trivial⟩
  | cons x xs ih =>
    obtain ⟨z,f⟩ := ih
    have co : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
    obtain ⟨y,_,d⟩ := invert_odd co (xs.length+1)
      (2*z-(100*L-15)*(firstDigit L+x.val))
    refine ⟨y,fun n p b => ?_⟩
    obtain ⟨eq,t⟩ := force_step (x:=x) d b (good_digit r p)
    exact ⟨eq,f _ (forward r p) t⟩

theorem read_good (m : ℕ) (p : Good L a n) :
    ∃ xs : List (Fin 2), xs.length=m ∧ Reads L a n xs := by
  induction m generalizing n with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ m ih =>
    obtain ⟨xs,len,q⟩ := ih (forward r p)
    rcases good_digit r p with z|z
    · exact ⟨0::xs,by simp [len],by rw [Reads]; simpa using And.intro z q⟩
    exact ⟨1::xs,by simp [len],by rw [Reads]; simpa using And.intro z q⟩

end Greedy.Switch.Rays

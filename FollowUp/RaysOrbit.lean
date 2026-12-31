module

public import FollowUp.RaysCover

/-!
# Repeated blocks on a fixed ray and nonperiodicity
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def orbit (L : ℕ) (a : ℕ → ℤ) (n k : ℕ) : ℤ :=
  disc L a ((10*L)^k*n)

def digit (L : ℕ) (a : ℕ → ℤ) (n k : ℕ) : ℤ :=
  remainder L a ((10*L)^k*n)

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}

theorem orbit_step (L : ℕ) (a : ℕ → ℤ) (n k : ℕ) :
    2*orbit L a n (k+1)-3*orbit L a n k=(100*(L:ℤ)-15)*digit L a n k := by
  rw [orbit,orbit,digit,pow_succ',mul_assoc,cleared]

theorem same_block (p : ∀ k<m, digit L a n (i+k)=digit L a n (j+k)) :
    (2:ℤ)^m ∣ orbit L a n j-orbit L a n i := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
    have w := ih (i:=i+1) (j:=j+1) (by
      intro k l
      rw [show i+1+k=i+(k+1) by omega,show j+1+k=j+(k+1) by omega]
      exact p _ (by omega))
    have f := orbit_step L a n i
    have g := orbit_step L a n j
    have q : digit L a n i=digit L a n j := p 0 (by omega)
    rw [q] at f
    have co : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
    apply co.pow_left.dvd_of_dvd_mul_left
    rw [pow_succ',show 3*(orbit L a n j-orbit L a n i)=
      2*(orbit L a n (j+1)-orbit L a n (i+1)) by omega]
    exact mul_dvd_mul_left 2 w

variable (r : Run (P L h) Q a)
include r

theorem orbit_increasing (p : 1≤n) : StrictMono (orbit L a n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold orbit
  rw [pow_succ',mul_assoc]
  let j := (10*L)^k*n
  have u : 0<j := by unfold j; exact Nat.mul_pos (pow_pos (by omega) _) p
  change disc L a j<disc L a (10*L*j)
  by_cases q : j=1
  · rw [q]
    have z : disc L a 1= -40*(L:ℤ) := by
      simp [disc,below,countTerms]
    have := positive r (n:=10*L*1) (by omega)
    omega
  have := positive r (n:=j) (by omega)
  have := (sharp_bound r j).1
  omega

theorem repeated (p : 1≤n) (l : i<j)
    (q : ∀ k<m, digit L a n (i+k)=digit L a n (j+k)) :
    (2:ℤ)^m≤orbit L a n j-orbit L a n i :=
  Int.le_of_dvd (sub_pos.mpr (orbit_increasing r p l)) (same_block q)

theorem distinct_tails (p : 1≤n) (l : i<j) :
    ∃ k, digit L a n (i+k)≠digit L a n (j+k) := by
  let d := orbit L a n j-orbit L a n i
  have u := Nat.lt_two_pow_self (n:=d.toNat)
  by_contra! same
  have f : (2:ℤ)^d.toNat≤d := repeated r p l (m:=d.toNat) (fun k _ => same k)
  have w : (2:ℤ)^d.toNat=↑(2^d.toNat:ℕ) := by push_cast; rfl
  omega

end Greedy.Switch.Rays

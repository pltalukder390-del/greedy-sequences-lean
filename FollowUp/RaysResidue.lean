module

public import FollowUp.RaysTree

/-!
# Uniform coverage of all dyadic residue classes of the discrepancy
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}

theorem invert_odd {x : ℤ} (co : IsCoprime x 2) (m : ℕ) (z : ℤ) :
    ∃ u : ℕ, u<2^m ∧ (2:ℤ)^m ∣ x*u-z := by
  obtain ⟨c,d,e⟩ := co.pow_right (n:=m)
  have pos : (0:ℤ)<2^m := by positivity
  have p := Int.emod_nonneg (c*z) pos.ne'
  have q := Int.emod_lt_of_pos (c*z) pos
  refine ⟨((c*z)%2^m).toNat,?_,?_⟩
  · have q' : ((c*z)%2^m).toNat<((2:ℤ)^m).toNat := by omega
    simpa using q'
  rw [Int.toNat_of_nonneg p]
  refine ⟨-(x*((c*z)/2^m)+d*z),?_⟩
  have t := Int.ediv_mul_add_emod (c*z) ((2:ℤ)^m)
  linarith only [congrArg (fun w : ℤ => w*z) e,congrArg (fun w : ℤ => x*w) t]

theorem many {M : ℕ} (s : 2^m*2^t≤3^t) (g : 3^t*3≤2^t*(M-3)) :
    2^m≤M := by
  apply le_of_mul_le_mul_left _ (show 0<2^t by positivity)
  calc
    2^t*2^m = 2^m*2^t := by ring
    _ ≤ 3^t := s
    _ ≤ 3^t*3 := by omega
    _ ≤ 2^t*(M-3) := g
    _ ≤ 2^t*M := Nat.mul_le_mul_left _ (by omega)

variable (r : Run (P L h) Q a)
include r

theorem residue_at (i : ℕ) (s : 2^m*2^t≤3^t) (z : ℤ) :
    ∃ j, Within L a i (t+2) j ∧ Endpoint a j ∧
      (2:ℤ)^m ∣ disc L a (a j).toNat-z := by
  obtain ⟨M,g,b,p⟩ := levels r i t
  have co : IsCoprime (15:ℤ) 2 := ⟨1,-7,by decide⟩
  obtain ⟨u,l,d⟩ := invert_odd co m (5*b+80*L-z)
  obtain ⟨j,f,e,v⟩ := p u (le_trans l.le (many s g))
  refine ⟨j,f,e,?_⟩
  rw [at_term r,v,e.2]
  convert dvd_neg.mpr d using 1
  ring

theorem anchor (N t : ℕ) :
    ∃ i, (N:ℤ)≤(10*(L:ℤ))^t*a i ∧
      (10*(L:ℤ))^t*a i≤N+5*(10*(L:ℤ))^t := by
  classical
  have p := one_le_pow₀ (show 1≤10*(L:ℤ) by omega) (n:=t)
  have ex : ∃ i, (N:ℤ)≤(10*(L:ℤ))^t*a i := by
    have le := r.growth N
    exact ⟨N,(show (N:ℤ)≤a N by omega).trans (le_mul_of_one_le_left (r.pos N).le p)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases q : Nat.find ex with
  | zero => rw [r.first,mul_one]; omega
  | succ i =>
    have b := Nat.find_min ex (show i<Nat.find ex by omega)
    have f := mul_le_mul_of_nonneg_left (gaps r i) (show 0≤(10*(L:ℤ))^t by omega)
    linarith only [b,f]

theorem residues (N : ℕ) (s : 2^m*2^t≤3^t) (z : ℤ) :
    ∃ n, N≤n ∧ n<N+11*(10*L)^(t+2) ∧ Good L a n ∧ (2:ℤ)^m ∣ disc L a n-z := by
  obtain ⟨i,lo,hi⟩ := anchor r N (t+2)
  obtain ⟨j,⟨x,y⟩,e,v⟩ := residue_at r i s z
  have p := r.pos j
  have bound : a j<(N:ℤ)+↑(11*(10*L)^(t+2):ℕ) := by
    push_cast
    linarith only [hi,y]
  exact ⟨(a j).toNat,by omega,by omega,e.good (by omega),v⟩

end Greedy.Switch.Rays

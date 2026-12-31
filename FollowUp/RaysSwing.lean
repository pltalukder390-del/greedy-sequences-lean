module

public import FollowUp.RaysCover

/-!
# Power bounds for the oscillation on every translated interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def rate (L : ℕ) : ℤ := 4*(100*(L:ℤ)-15)
def variation (L : ℕ) : ℤ := 2*(2*rate L+error (10*L) 2 (rate L))

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {N W : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem precise_law : Law (10*L) 3 2 (rate L) (disc L a) := by
  refine ⟨by omega,by decide,by decide,by omega,⟨-1,1,by decide⟩,?_,start_zero L a,?_,?_⟩
  · unfold rate; omega
  · intro j; exact (increment r j).trans (by unfold rate; omega)
  intro j
  obtain ⟨p,q⟩ := sharp_bound r j
  rwa [abs_of_nonneg p]

theorem window_upper (t : ℕ) (x : N≤j) (y : j≤N+(10*L)^t) :
    (2:ℤ)^t*|disc L a j-disc L a N|≤3^t*variation L := by
  let z := (10*L)^t
  let u := N/z
  have zp : 0<z := pow_pos (by omega) _
  have i : z*u≤N := by rw [mul_comm]; exact Nat.div_mul_le_self N z
  have e : N<z*(u+1) := Nat.lt_mul_div_succ _ zp
  have f : j≤z*(u+2) := by
    rw [show u+2=u+1+1 by omega,mul_add z (u+1) 1,mul_one]
    exact le_trans y (Nat.add_le_add_right e.le _)
  have a1 := (precise_law r).coarse t u j 2 (le_trans i x) f
  have a2 := (precise_law r).coarse t u N 2 i (le_trans x f)
  have d := abs_sub_le ((2:ℤ)^t*disc L a j) (3^t*disc L a u) (2^t*disc L a N)
  rw [abs_sub_comm ((3:ℤ)^t*disc L a u),← mul_sub,abs_mul,
    abs_of_nonneg (show (0:ℤ)≤2^t by positivity)] at d
  unfold variation
  push_cast at a1 a2
  linarith only [a1,a2,d]

theorem lower (p : Covers L a N W (m+1)) (small : W≤(10*L)^t) :
    (2:ℤ)^t*2^m≤3^t*variation L := by
  obtain ⟨n,e,f,g⟩ := necessary r p
  exact (mul_le_mul_of_nonneg_left g (by positivity)).trans
    (window_upper r t e (by omega))

theorem window_lower (N t : ℕ) :
    ∃ x y, N≤x ∧ x<N+11*(10*L)^(t+2) ∧ N≤y ∧ y<N+11*(10*L)^(t+2) ∧
      45*(3:ℤ)^t≤2^t*(disc L a x-disc L a y) := by
  obtain ⟨i,lo,hi⟩ := anchor r N (t+2)
  obtain ⟨M,g,b,p⟩ := levels r i t
  have get (u : ℕ) (le : u≤M) :
      ∃ n, N≤n ∧ n<N+11*(10*L)^(t+2) ∧
        disc L a n=5*b+80*(L:ℤ)-15*u := by
    obtain ⟨j,⟨v,w⟩,s,z⟩ := p u le
    have bound : a j<(N:ℤ)+↑(11*(10*L)^(t+2):ℕ) := by
      push_cast
      linarith only [hi,w]
    have := r.pos j
    refine ⟨(a j).toNat,by omega,by omega,?_⟩
    rw [at_term r,z,s.2]
    ring
  obtain ⟨x,lx,hx,a0⟩ := get 0 (by omega)
  obtain ⟨y,ly,hy,aM⟩ := get M le_rfl
  have b0 : 3^t*3≤2^t*M := le_trans g (Nat.mul_le_mul_left _ (by omega))
  have b1 : (3:ℤ)^t*3≤2^t*M := by exact_mod_cast b0
  refine ⟨x,y,lx,hx,ly,hy,?_⟩
  rw [a0,aM]
  push_cast
  linarith only [b1]

end Greedy.Switch.Rays
